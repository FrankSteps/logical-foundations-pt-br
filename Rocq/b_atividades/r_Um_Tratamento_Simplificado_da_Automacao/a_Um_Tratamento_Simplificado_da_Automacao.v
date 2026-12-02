(* AltAuto *)

(* Um Tratamento Simplificado da Automação *)

(* Até agora, fizemos todas as nossas provas usando apenas um pequeno punhado de táticas do Rocq e 
ignorando completamente seus recursos poderosos para construir partes de provas automaticamente. 
Acostumar-se a eles vai exigir algum trabalho — a automação do Rocq é uma ferramenta potente —, 
mas permitirá escalar nossos esforços para definições mais complexas e propriedades mais 
interessantes sem ficarmos sobrecarregados por detalhes repetitivos, chatos e de baixo nível. 
Neste capítulo, aprenderemos sobre:

    - táticas compostas / combinadores de táticas (tacticals), que permitem combinar táticas;

    - novas táticas que tornam o trabalho com nomes de hipóteses menos exigente e mais fácil de 
      manter;

    - solucionadores automáticos que conseguem provar classes limitadas de teoremas sem nenhuma 
      ajuda humana;

    - busca de provas com a tática auto; e

    - a linguagem Ltac para escrever táticas.

Esses recursos possibilitam provas surpreendentemente curtas. Usados adequadamente, também podem 
tornar as provas mais fáceis de manter e mais resistentes a mudanças nas definições subjacentes. 
Este capítulo é uma alternativa à combinação de Imp e Auto, que cobrem aproximadamente o mesmo 
material sobre automação, mas no contexto da metateoria de linguagens de programação. Um 
tratamento mais aprofundado de auto pode ser encontrado no capítulo UseAuto em Programming 
Language Foundations. *)

Set Warnings "-notation-overridden,-notation-incompatible-prefix".
From Stdlib Require Import Arith List.
Require Import LFPTBR.g_IndProp.a_IndProp.

(* Como uma ilustração simples dos benefícios da automação, vamos considerar outro problema sobre 
expressões regulares, que formalizamos em IndProp. Um dado conjunto de cadeias (strings) pode ser 
denotado por várias expressões regulares diferentes. Por exemplo, App EmptyString re casa 
exatamente com as mesmas cadeias que re. Podemos escrever uma função que ''otimiza'' qualquer 
expressão regular em uma potencialmente mais simples aplicando esse fato ao longo de toda a 
expressão regular. (Note que, por simplicidade, a função não otimiza expressões que surgem como 
resultado de outras otimizações.) *)

Fixpoint re_opt_e {T:Type} (er: exp_reg T) : exp_reg T :=
  match er with
  | Concatenar CadeiaVazia er2 => re_opt_e er2
  | Concatenar er1 er2 => Concatenar (re_opt_e er1) (re_opt_e er2)
  | Uniao er1 er2 => Uniao (re_opt_e er1) (re_opt_e er2)
  | Estrela er => Estrela (re_opt_e er)
  | _ => er
  end.

(* Gostaríamos de mostrar a equivalência das expressões regulares com sua forma ''otimizada''. Uma 
direção dessa equivalência é semelhante a esta (a outra é parecida). *)

Lemma re_opt_e_match : forall T (re: exp_reg T) s,
  s =~ re -> s =~ re_opt_e re.
Proof.
  intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2].
  - (* MVazio *) simpl. apply MVazio.
  - (* MChar *) simpl. apply MChar.
  - (* MConcatenar *) simpl.
    destruct re1.
    + apply MConcatenar.
      * apply IH1.
      * apply IH2.
    + inversion Hmatch1. simpl. apply IH2.
    + apply MConcatenar.
      * apply IH1.
      * apply IH2.
    + apply MConcatenar.
      * apply IH1.
      * apply IH2.
    + apply MConcatenar.
      * apply IH1.
      * apply IH2.
    + apply MConcatenar.
      * apply IH1.
      * apply IH2.
  - (* MUniaoDireita *) simpl. apply MUniaoEsquerda. apply IH.
  - (* MUniaoEsquerda *) simpl. apply MUniaoDireita. apply IH.
  - (* MEstrela0 *) simpl. apply MEstrela0.
  - (* MEstrelaConcatenar *) simpl. apply MEstrelaConcatenar.
    * apply IH1.
    * apply IH2.
Qed.

(* A quantidade de repetição nessa prova é irritante. E, se quiséssemos estender a função de 
otimização para lidar com outras oportunidades de reescrita semelhantes, isso começaria a se 
tornar um problema real. Podemos simplificar a prova usando táticos (tacticals), aos quais 
passaremos a seguir. *)

(************************************* Táticos (Tacticals) ***************************************)

(* Tacticals são táticas que recebem outras táticas como argumentos — ''táticas de ordem superior'',
por assim dizer. *)

(*** O tático try ***)

(* Se T é uma tática, então try T é uma tática idêntica a T, exceto que, se T falhar, try T 
conclui com sucesso sem fazer absolutamente nada, em vez de falhar. *)

Theorem silly1 : forall n, 1 + n = S n.
Proof. try reflexivity. (* Isso apenas aplica a reflexividade. *) Qed.

Theorem silly2 : forall (P : Prop), P -> P.
Proof.
  intros P HP.
  Fail reflexivity.
  try reflexivity. (* o estado da prova permanece inalterado *)
  apply HP.
Qed.

(* Não há um motivo real para usar try em provas totalmente manuais como estas, mas ele é muito 
útil para fazer provas automatizadas em conjunto com o tático ;, que mostraremos a seguir. *)

(*** O Tático de Sequência ; (Forma Simples) ***)

(* Em sua forma mais comum, o tático de sequência, escrito com ponto e vírgula ;, recebe duas 
táticas como argumentos. A tática composta T; T' primeiro executa T e, em seguida, executa T' em 
cada subobjetivo gerado por T.

Por exemplo, considere o seguinte lema trivial: *)

Lemma simple_semi : forall n, (n + 1 =? 0) = false.
Proof.
  intros n.
  destruct n eqn:E.
  (* Deixa dois subobjetivos, que são resolvidos de forma idêntica... *)
  - (* n=0 *) simpl. reflexivity.
  - (* n=Sn' *) simpl. reflexivity.
Qed.

(* Podemos simplificar esta prova usando o tático ; : *)

Lemma simple_semi' : forall n, (n + 1 =? 0) = false.
Proof.
  intros n.
  (* aplica destruct no objetivo atual *)
  destruct n;
  (* em seguida, aplica simpl em cada subobjetivo resultante *)
  simpl;
  (* e aplica reflexivity em cada subobjetivo resultante *)
  reflexivity.
Qed.

(* Ou, de forma ainda mais concisa, o destruct pode fazer o intro, e o simpl pode ser omitido: *)

Lemma simple_semi'' : forall n, (n + 1 =? 0) = false.
Proof.
  destruct n; reflexivity.
Qed.

(* Exercício *)
(* Prove os teoremas a seguir usando try e ;. Assim como em simple_semi'' acima, cada script de 
prova deve ser uma sequência t1; ...; tn. de táticas, e deve haver apenas um ponto final entre Proof. 
e Qed.. Vamos chamar isso de prova ''de uma tacada só'' (one shot). *)

Theorem andb_eq_orb :
  forall (b c : bool),
  (andb b c = orb b c) ->
  b = c.
Proof.
  destruct b, c; 
  try discriminate; try reflexivity.
Qed.

Theorem add_assoc : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof.
  induction n; intros; simpl; 
  try rewrite IHn; reflexivity.
Qed.

From Stdlib Require Import Lists.List. 
Import ListNotations.

Fixpoint nonzeros (lst : list nat) :=
  match lst with
  | [] => []
  | 0 :: t => nonzeros t
  | h :: t => h :: nonzeros t
  end.

Lemma nonzeros_app : forall lst1 lst2 : list nat,
  nonzeros (lst1 ++ lst2) = (nonzeros lst1) ++ (nonzeros lst2).
Proof.
  induction lst1 as [| h t IHt]; intros; simpl;
  try reflexivity;
  destruct h; simpl;
  try rewrite IHt; try reflexivity.
Qed.

(* Usando try e ; juntos, podemos melhorar a prova sobre otimização de expressões regulares. *)

Lemma re_opt_e_match' : forall T (re: exp_reg T) s,
  s =~ re -> s =~ re_opt_e re.
Proof.
  intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2];
    (* Faz o simpl para todos os casos aqui: *)
    simpl.
- (* MVazio *) apply MVazio.
- (* MChar *) apply MChar.
- (* MConcatenar *)
    destruct re1;
    (* A maioria dos casos segue a mesma fórmula. Note que apply MConcatenar gera dois
       subobjetivos: try apply IH1 é executado em _ambos_
       e tem sucesso no primeiro, mas não no segundo; apply IH2
       é então executado nesse objetivo restante. *)
    try (apply MConcatenar; try apply IH1; apply IH2).
    (* O caso interessante, no qual try... não faz nada, é quando
       re1 = CadeiaVazia. Nesse caso, temos que recorrer ao fato de
       que re1 casa apenas com a string vazia: *)
    inversion Hmatch1. simpl. apply IH2.
- (* MUniaoEsquerda *) apply MUniaoEsquerda. apply IH.
- (* MUniaoDireita *) apply MUniaoDireita. apply IH.
- (* MEstrela0 *) apply MEstrela0.
- (* MEstrelaConcatenar *) apply MEstrelaConcatenar. apply IH1. apply IH2.
Qed.

(*** O Tático de Sequência ; (Forma Local) ***)

(* tático de sequência ; também tem uma forma mais geral do que o simples T; T' que vimos acima. 
Se T, T1, ..., Tn são táticas, então 

[ T; [T1 | T2 | ... | Tn] ]

é uma tática que primeiro executa T e depois executa localmente T1 no primeiro subobjetivo gerado 
por T, executa localmente T2 no segundo subobjetivo, e assim por diante. Portanto, T; T' é 
equivalente a executar localmente T' em todos os subobjetivos: 

 T; [T' | T' | ... | T']
 
Por exemplo, a prova a seguir deixa claro quais táticas são usadas para resolver o caso base 
versus o caso indutivo. *)

Theorem app_length : forall (X : Type) (lst1 lst2 : list X),
    length (lst1 ++ lst2) = (length lst1) + (length lst2).
Proof.
  intros; induction lst1;
    [reflexivity | simpl; rewrite IHlst1; reflexivity].
Qed.

(* A tática de identidade idtac sempre é bem-sucedida sem alterar o estado da prova. Podemos 
usá-la para fatorar a reflexividade na prova anterior. *)

Theorem app_length' : forall (X : Type) (lst1 lst2 : list X),
    length (lst1 ++ lst2) = (length lst1) + (length lst2).
Proof.
  intros; induction lst1;
    [idtac | simpl; rewrite IHlst1];
    reflexivity.
Qed.

(* Exercício *)
(* Prove o teorema a seguir com uma prova em um único passo (ou ''de uma vez só''), mas desta vez 
não use try. *)

Theorem add_assoc' : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof. 
  induction n; [idtac | intros; rewrite add_assoc]; reflexivity.
Qed.

(* Podemos usar a forma local do tático de sequência para fornecer uma versão um pouco mais 
enxuta (ou organizada) da nossa prova de otimização. Duas linhas mudam, conforme mostrado abaixo 
com <===. *)

Lemma re_opt_e_match'' : forall T (re: exp_reg T) s,
  s =~ re -> s =~ re_opt_e re.
Proof.
  intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2];
    (* Faz o simpl para cada caso aqui: *)
    simpl.
- (* MVazio *) apply MVazio.
- (* MChar *) apply MChar.
- (* MConcatenar *)
    destruct re1;
    try (apply MConcatenar; [apply IH1 | apply IH2]). (* <=== *)
    inversion Hmatch1. simpl. apply IH2.
- (* MUniaoEsquerda *) apply MUniaoEsquerda. apply IH.
- (* MUniaoDireita *) apply MUniaoDireita. apply IH.
- (* MEstrela0 *) apply MEstrela0.
- (* MEstrelaConcatenar *) apply MEstrelaConcatenar; [apply IH1 | apply IH2]. (* <=== *)
Qed.

(* A forma local também pode ser usada com .. no meio da lista de táticas: 

[ T; [T1 .. | Tn] ]. 

Isso faz com que T1 seja aplicado à primeira meta, Tn seja aplicado à última meta, e T1 também 
seja aplicado a todas as metas entre a primeira e a última. Note que não há barra entre T1 e .. . 
A barra pode ser colocada, porém: 

[ T; [T1 | .. | Tn] ]. 

Nesse caso, nenhuma tática é aplicada às metas entre a primeira e a última. Outras táticas podem 
aparecer na lista antes ou depois do .., ou podem ser omitidas: 

  - T; [T1 | T2 .. | Tn' | Tn]

  - T; [T1 ..]

  - T; [.. | Tn]

É claro que apenas um .. pode aparecer na lista, pois caso contrário seria ambíguo quantas vezes 
repetir a tática. Como exemplo, aqui está um lema que provamos em IndProp: *)

Lemma star_app': forall T (s1 s2 : list T) (re : exp_reg T),
  s1 =~ Estrela re ->
  s2 =~ Estrela re ->
  s1 ++ s2 =~ Estrela re.
Proof.
  intros T s1 s2 re H1.
  remember (Estrela re) as re' eqn:Eq.
  induction H1
    as [|x'|s1 re1 s2' re2 Hmatch1 IH1 Hmatch2 IH2
        |s1 re1 re2 Hmatch IH|re1 s2' re2 Hmatch IH
        |re''|s1 s2' re'' Hmatch1 IH1 Hmatch2 IH2].
  - (* MVazio *) discriminate.
  - (* MChar *) discriminate.
  - (* MConcatenar *) discriminate.
  - (* MUniaoEsquerda *) discriminate.
  - (* MUniaoDireita *) discriminate.
  - (* MEstrela0 *) intros H. apply H.
  - (* MEstrelaConcatenar *)
    intros H1. rewrite <- app_assoc.
    apply MEstrelaConcatenar.
    + apply Hmatch1.
    + apply IH2.
      * apply Eq.
      * apply H1.
Qed.

(* Usando .., podemos encurtá-lo (ou reduzi-lo) da seguinte forma: *)

Lemma star_app'': forall T (s1 s2 : list T) (re : exp_reg T),
  s1 =~ Estrela re ->
  s2 =~ Estrela re ->
  s1 ++ s2 =~ Estrela re.
Proof.
  intros T s1 s2 re H1.
  remember (Estrela re) as re' eqn:Eq.
  induction H1
    as [|x'|s1 re1 s2' re2 Hmatch1 IH1 Hmatch2 IH2
        |s1 re1 re2 Hmatch IH|re1 s2' re2 Hmatch IH
        |re''|s1 s2' re'' Hmatch1 IH1 Hmatch2 IH2];
    [discriminate .. | intros H; apply H | idtac]. (* <=== *)
  (* MEstrelaConcatenar *)
  intros H1. rewrite <- app_assoc.
  apply MEstrelaConcatenar.
  + apply Hmatch1.
  + apply IH2.
    * apply Eq.
    * apply H1.
Qed.

(*** O Tático repeat ***)

(* O tático repeat recebe outra tática e continua aplicando-a até que ela falhe ou pare de fazer 
progresso. Aqui está um exemplo mostrando que 10 está em uma lista longa: *)

Theorem In10 : In 10 [1;2;3;4;5;6;7;8;9;10].
Proof.
  repeat (try (left; reflexivity); right).
Qed.

(* A tática repeat T nunca falha: se a tática T não se aplicar à meta original, então repeat ainda 
assim é bem-sucedida sem alterar a meta original (ou seja, ela repete zero vezes). *)

Theorem In10' : In 10 [1;2;3;4;5;6;7;8;9;10].
Proof.
  repeat (left; reflexivity).
  repeat (right; try (left; reflexivity)).
Qed.

(* A tática repeat T também não possui nenhum limite superior para o número de vezes que aplica T. 
Se T for uma tática que sempre é bem-sucedida, então repeat T entrará em loop infinito (por 
exemplo, repeat simpl entra em loop, já que simpl sempre é bem-sucedida). A avaliação na linguagem 
de termos do Rocq, Gallina, tem terminação garantida, mas a avaliação de táticas não tem. Isso não 
afeta a consistência lógica do Rocq, no entanto, pois o papel de repeat e de outras táticas é 
guiar o Rocq na construção de provas. Se o processo de construção divergir, isso significa 
simplesmente que falhamos em construir uma prova, e não que construímos uma prova incorreta. *)

(* Exerício *)
(* Prove que 100 é par. O seu script de prova deve ser bem curto. *)

Theorem ev100: ev 100.
Proof.
  repeat (apply ev_SS); apply ev_0.
Qed. 

(*** Um Exercício de Otimização *)

(* Considere esta versão mais poderosa do otimizador de expressões regulares. *)

Fixpoint re_opt {T:Type} (re: exp_reg T) : exp_reg T :=
  match re with
  | Concatenar _ ConjuntoVazio => ConjuntoVazio
  | Concatenar CadeiaVazia re2 => re_opt re2
  | Concatenar re1 CadeiaVazia => re_opt re1
  | Concatenar re1 re2 => Concatenar (re_opt re1) (re_opt re2)
  | Uniao ConjuntoVazio re2 => re_opt re2
  | Uniao re1 ConjuntoVazio => re_opt re1
  | Uniao re1 re2 => Uniao (re_opt re1) (re_opt re2)
  | Estrela ConjuntoVazio => CadeiaVazia
  | Estrela CadeiaVazia => CadeiaVazia
  | Estrela re => Estrela (re_opt re)
  | ConjuntoVazio => ConjuntoVazio
  | CadeiaVazia => CadeiaVazia
  | Char x => Char x
  end.

(* Aqui está uma prova manual incrivelmente tediosa de (uma direção da)
sua corretude: *)

  Lemma re_opt_match : forall T (re: exp_reg T) s,
  s =~ re -> s =~ re_opt re.
Proof.
  intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2].
  - (* MVazio *) simpl. apply MVazio.
  - (* MChar *) simpl. apply MChar.
  - (* MConcatenar *) simpl.
    destruct re1.
    + inversion IH1.
    + inversion IH1. simpl. destruct re2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
      * apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r. apply IH1.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r. apply IH1.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r. apply IH1.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
    + destruct re2.
      * inversion IH2.
      * inversion IH2. rewrite app_nil_r. apply IH1.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
      * apply MConcatenar.
        -- apply IH1.
        -- apply IH2.
  - (* MUniaoEsquerda *) simpl.
    destruct re1.
    + inversion IH.
    + destruct re2.
      * apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
    + destruct re2.
      * apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
      * apply MUniaoEsquerda. apply IH.
  - (* MUniaoDireita *) simpl.
    destruct re1.
    + apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
    + destruct re2.
      * inversion IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
      * apply MUniaoDireita. apply IH.
 - (* MEstrela0 *) simpl.
    destruct re.
    + apply MVazio.
    + apply MVazio.
    + apply MEstrela0.
    + apply MEstrela0.
    + apply MEstrela0.
    + simpl.
      destruct re.
      * apply MEstrela0.
      * apply MEstrela0.
      * apply MEstrela0.
      * apply MEstrela0.
      * apply MEstrela0.
      * apply MEstrela0.
 - (* MEstrelaConcatenar *) simpl.
   destruct re.
   + inversion IH1.
   + inversion IH1. inversion IH2. apply MVazio.
   + apply estrela_concatenar.
     * apply MEstrela1. apply IH1.
     * apply IH2.
   + apply estrela_concatenar.
     * apply MEstrela1. apply IH1.
     * apply IH2.
   + apply estrela_concatenar.
     * apply MEstrela1. apply IH1.
     * apply IH2.
   + apply estrela_concatenar.
     * apply MEstrela1. apply IH1.
     * apply IH2.
Qed.

(* Use os táticos descritos até agora para encurtar a prova. A prova
acima tem cerca de 200 linhas. Reduza-a para 50 linhas ou menos com
densidade semelhante. Resolva cada um dos sete marcadores de nível
superior com uma prova de uma única linha/passo (''one-shot proof'').

Dica: use uma abordagem de baixo para cima (''bottom-up''). Primeiro,
copie e cole a prova inteira abaixo. Em seguida, automatize primeiro
os marcadores mais internos, avançando para os mais externos.
Verifique com frequência se a prova inteira ainda compila. Se não
compilar, desfaça as alterações mais recentes até voltar a uma prova
que compila. *)

Lemma re_opt_match' : forall T (re: exp_reg T) s,
  s =~ re -> s =~ re_opt re.
Proof.
 intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2].
  - (* MVazio *) simpl; apply MVazio.
  - (* MChar *) simpl; apply MChar.
  - (* MConcatenar *) simpl;
    destruct re1; [inversion IH1 | inversion IH1; simpl; destruct re2; repeat (apply IH2) | 
      destruct re2; 
      [inversion IH2 | inversion IH2; rewrite app_nil_r; apply IH1 
      |apply MConcatenar; try apply IH1; apply IH2..]..].
  - (* MUniaoEsquerda *) simpl;
    destruct re1; [inversion IH |destruct re2; [apply IH | apply MUniaoEsquerda; apply IH ..]..].
  - (* MUniaoDireita *) simpl;
    destruct re1; [apply IH |destruct re2; [inversion IH | apply MUniaoDireita; apply IH ..].. ].
 - (* MEstrela0 *) simpl;
    destruct re; try apply MVazio; try apply MEstrela0.
 - (* MEstrelaConcatenar *) simpl;
   destruct re; [inversion IH1 | inversion IH1; inversion IH2; apply MVazio 
   | apply estrela_concatenar; [apply MEstrela1; apply IH1 |  apply IH2]..].
Qed.

(*********************** Táticas que Tornam Desnecessário Mencionar Nomes ************************)

(* Até agora, temos dependido de conhecer os nomes das hipóteses. Por exemplo, para provar o 
teorema simples a seguir, nós codificamos diretamente o nome HP: *)

Theorem hyp_name : forall (P : Prop), P -> P.
Proof.
  intros P HP. apply HP.
Qed.

(* Tivemos o trabalho de inventar um nome para HP e, depois, tivemos que lembrar desse nome. Se 
mais tarde mudarmos o nome em um lugar, teremos que mudá-lo em todos os outros. Da mesma forma, se 
adicionarmos novos argumentos ao teorema, teremos que ajustar a lista do intros. Isso torna 
difícil manter provas grandes. Por isso, o Rocq fornece vários táticos que permitem escrever 
scripts de prova sem fixar nomes diretamente no código. *)

(*** A tática assumption ***)

(* A tática assumption é útil para simplificar a prova acima. Ele procura entre as hipóteses e, se 
encontrar a meta como uma delas, a utiliza para concluir a prova. *)

Theorem no_hyp_name : forall (P : Prop), P -> P.
Proof.
  intros. assumption.
Qed.

(* Alguns podem argumentar, pelo contrário, que os nomes das hipóteses melhoram a autodocumentação 
dos scripts de prova. Talvez melhorem, às vezes. Mas, no caso das duas provas acima, a primeira 
menciona detalhes desnecessários, ao passo que a segunda poderia ser parafraseada simplesmente 
como ''a conclusão segue das hipóteses''.

De qualquer forma, ao contrário das (boas) provas matemáticas informais, os scripts de prova do 
Rocq geralmente não são tão esclarecedores para os leitores. Preocupações com nomes ricos e 
autodocumentados para hipóteses podem ser descabidas. *)

(*** A tática contradiction ***)

(* A tática contradiction lida com algumas situações pontuais (ad hoc) em que uma hipótese contém 
False, ou em que duas hipóteses derivam False. *)

Theorem false_assumed : False -> 0 = 1.
Proof.
  intros H. destruct H.
Qed.

Theorem false_assumed' : False -> 0 = 1.
Proof.
  intros. contradiction.
Qed.

Theorem contras : forall (P : Prop), P -> ~ P -> 0 = 1.
Proof.
  intros P HP HNP. exfalso. apply HNP. apply HP.
Qed.

Theorem contras' : forall (P : Prop), P -> ~ P -> 0 = 1.
Proof.
  intros. contradiction.
Qed.

(*** A tática subst ***)

(* A tática subst substitui um identificador em todos os lugares e o elimina do contexto. Isso nos 
ajuda a evitar nomear hipóteses em reescritas (rewrites). *)

Theorem many_eq : forall (n m o p : nat),
  n = m ->
  o = p ->
  [n; o] = [m; p].
Proof.
  intros n m o p Hnm Hop. rewrite Hnm. rewrite Hop. reflexivity.
Qed.

Theorem many_eq' : forall (n m o p : nat),
  n = m ->
  o = p ->
  [n; o] = [m; p].
Proof.
  intros. subst. reflexivity.
Qed.

(* Na verdade, existem duas formas dessa tática. 

  - subst x encontra uma hipótese x = e ou e = x no contexto, substitui x por e em todo o contexto 
    e na meta atual, e remove a hipótese do contexto. 
    
  - subst substitui todas as hipóteses da forma x = e ou e = x. *)

(*** A tática constructor ***)

(* A tática constructor tenta encontrar um construtor c (a partir da definição Inductive 
apropriada no ambiente atual) que possa ser aplicado para resolver a meta atual. *)

Check ev_0 : ev 0.
Check ev_SS : forall n : nat, ev n -> ev (S (S n)).

Example constructor_example: forall (n:nat),
    ev (n + n).
Proof.
  induction n; simpl.
- constructor. (* aplica ev_0 *)
- rewrite Nat.add_comm. simpl. constructor. (* aplica ev_SS *)
    assumption.
Qed.

(* Aviso: se mais de um construtor puder ser aplicado, constructor escolhe o primeiro, na ordem 
em que foram definidos na definição Inductive. Esse pode não ser o que você deseja. *)

(*********************************** Solucionadores Automáticos **********************************)

(* O Rocq possui várias táticas de propósito específico que conseguem resolver certos tipos de 
metas de maneira completamente automatizada. Essas táticas baseiam-se em algoritmos sofisticados 
desenvolvidos para verificação em domínios matemáticos ou lógicos específicos.

Alguns solucionadores automáticos são procedimentos de decisão, que são algoritmos que sempre 
terminam e sempre dão uma resposta correta. Aqui, isso significa que eles sempre encontram uma 
prova correta ou determinam corretamente que a meta é inválida. Outros solucionadores automáticos 
são incompletos: eles podem falhar em encontrar uma prova de uma meta válida. *)

(*** Aritmética Linear Inteira: A Tática lia ***)

(* A tática lia implementa um procedimento de decisão para a aritmética linear inteira, um 
subconjunto da lógica proposicional e da aritmética. Como entrada, ele aceita metas construídas da 
seguinte forma: 

  - variáveis e constantes do tipo nat, Z e outros tipos inteiros;

  - operadores aritméticos +, -, × e ^;

  - igualdade = e ordenação <, >, ≤, ≥; e

  - os conectivos lógicos ∧, ∨, ¬, → e ↔; e as constantes True e False.
  
Metas lineares envolvem (des)igualdades sobre expressões da forma c1 × x1 + ... + cn × xn, onde 
ci são constantes e xi são variáveis. 

  - Para metas lineares, o lia resolverá a meta ou falhará, significando que a meta é realmente 
    inválida. 
    
  - Para metas não lineares, o lia também resolverá a meta ou falhará. Mas, nesse caso, a falha não 
    significa necessariamente que a meta seja inválida — ela pode apenas estar além do alcance do 
    lia para provar devido à não linearidade. 
    
Além disso, o lia fará intros conforme necessário. *)

From Stdlib Require Import Lia.

Theorem lia_succeed1 : forall (n : nat),
  n > 0 -> n * 2 > n.
Proof. lia. Qed.

Theorem lia_succeed2 : forall (n m : nat),
    n * m = m * n.
Proof.
  lia. (* solucionável, embora não linear *)
Qed.

Theorem lia_fail1 : 0 = 1.
Proof.
  Fail lia. (* a meta é inválida *)
Abort.

Theorem lia_fail2 : forall (n : nat),
    n >= 1 -> 2 ^ n = 2 * 2 ^ (n - 1).
Proof.
  Fail lia. (* a meta é não linear, válida, mas insolúvel pelo lia *)
Abort.

(* Existem outras táticas que podem resolver metas aritméticas. As táticas ring e field, por 
exemplo, podem resolver equações sobre as estruturas algébricas de anéis (rings) e corpos (fields), 
das quais as táticas obtêm seus nomes. Essas táticas não executam intros. *)

From Stdlib Require Import Ring.

Theorem mult_comm : forall (n m : nat),
    n * m = m * n.
Proof.
  intros n m. ring.
Qed.

(*** Igualdades: A Tática congruence ***)

(* A tática lia utiliza fatos sobre adição e multiplicação para provar igualdades. Uma maneira mais 
básica de tratar tais fórmulas é considerar cada função que aparece nelas como uma caixa-preta: nada 
se sabe sobre o comportamento da função. Com base nas propriedades da própria igualdade, ainda é 
possível provar algumas fórmulas. Por exemplo, y = f x → g y = g (f x), mesmo que não saibamos 
nada sobre f ou g: *)

Theorem eq_example1 :
  forall (A B C : Type) (f : A -> B) (g : B -> C) (x : A) (y : B),
    y = f x -> g y = g (f x).
Proof.
  intros. rewrite H. reflexivity.
Qed.

(* As propriedades essenciais da igualdade são que ela é:

  - reflexiva

  - simétrica

  - transitiva

  - uma congruência: ela respeita a aplicação de funções e predicados.

É essa propriedade de congruência que estamos usando quando fazemos rewrite na prova acima: 
se a = b, então f a = f b. (O capítulo ProofObjects explora essa ideia mais a fundo sob o nome de 
''igualdade de Leibniz''.)

A tática congruence é um procedimento de decisão para igualdade com funções não interpretadas e 
outros símbolos. *)

Theorem eq_example1' :
  forall (A B C : Type) (f : A -> B) (g : B -> C) (x : A) (y : B),
    y = f x -> g y = g (f x).
Proof.
  congruence.
Qed.

(* A tática congruence consegue trabalhar com construtores, aproveitando inclusive a injetividade 
e a distintividade deles. *)

Theorem eq_example2 : forall (n m o p : nat),
    n = m ->
    o = p ->
    (n, o) = (m, p).
Proof.
  congruence.
Qed.

Theorem eq_example3 : forall (X : Type) (h : X) (t : list X),
    [] <> h :: t.
Proof.
  congruence.
Qed.

(*** Proposições: A Tática intuition ***)

(* Uma tautologia é uma fórmula lógica que é sempre provável. Uma fórmula é proposicional se não 
usa quantificadores — ou, pelo menos, se os quantificadores não precisam ser instanciados para 
realizar a prova. A tática intuition implementa um procedimento de decisão para tautologias 
proposicionais na lógica construtiva (isto é, intuicionista) do Rocq. Mesmo que uma meta não seja 
uma tautologia proposicional, o intuition ainda tentará reduzi-la a submetas mais simples. *)

Theorem intuition_succeed1 : forall (P : Prop),
    P -> P.
Proof. intuition. Qed.

Theorem intuition_succeed2 : forall (P Q : Prop),
    ~ (P \/ Q) -> ~ P /\  ~ Q.
Proof. intuition. Qed.

Theorem intuition_simplify1 : forall (P : Prop),
    ~ ~ P -> P.
Proof.
  intuition. (* não é uma fórmula construtivamente válida *)
Abort.

Theorem intuition_simplify2 : forall (x y : nat) (P Q : nat -> Prop),
  x = y /\ (P x -> Q x) /\ P x -> Q y.
Proof.
  Fail congruence. (* as proposições o bloqueiam *)
  intuition. (* o = o bloqueia, mas ele simplifica as proposições *)
  congruence.
Qed.

(* No exemplo anterior, nem congruence nem intuition conseguem resolver a meta sozinhos. Mas depois 
que o intuition simplifica as proposições envolvidas na meta, o congruence consegue ter sucesso. 
Para situações como essa, o intuition aceita um argumento opcional, que é um tático a ser aplicado 
a todas as metas não resolvidas que o intuition gerou. Usando isso, podemos oferecer uma prova 
mais curta: *)

Theorem intuition_simplify2' : forall (x y : nat) (P Q : nat -> Prop),
  x = y /\ (P x -> Q x) /\ P x -> Q y.
Proof.
  intuition congruence.
Qed.

(*** Exercícios com Solucionadores Automáticos ***)

(* Exercício *)
(* Os exercícios abaixo foram extraídos de capítulos anteriores, onde foram provados com scripts 
de prova (relativamente) longos. Cada um agora deve ser provável com apenas uma única chamada a um 
solucionador automático. *)

Theorem plus_id_exercise_from_basics : forall n m o : nat,
  n = m -> m = o -> n + m = m + o.
Proof. 
  lia.
Qed.

Theorem add_assoc_from_induction : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof. 
  lia.
Qed.

Theorem S_injective_from_tactics : forall (n m : nat),
  S n = S m ->
  n = m.
Proof. 
  congruence.
Qed.

Theorem or_distributes_over_and_from_logic : forall P Q R : Prop,
    P \/ (Q /\ R) <-> (P \/ Q) /\ (P \/ R).
Proof.
  intuition.
Qed.

(**************************************** Táticas de Busca ***************************************)

(* Os solvers automatizados que acabamos de discutir são capazes de encontrar provas em domínios 
específicos. Alguns deles podem levar em conta hipóteses locais, mas, no geral, não utilizam lemas 
personalizados que provamos nem lemas fornecidos por bibliotecas que carregamos.

Outro tipo de automação que o Rocq oferece faz exatamente isso: a tática auto e suas variantes 
buscam provas que possam ser montadas a partir de hipóteses e lemas. *)

(*** A Tática auto ***)

(* Até este capítulo, nossos scripts de prova aplicaram principalmente hipóteses ou lemas 
relevantes pelo nome, e um de cada vez. *)

Example auto_example_1 : forall (P Q R: Prop),
  (P -> Q) -> (Q -> R) -> P -> R.
Proof.
  intros P Q R H1 H2 H3.
  apply H2. apply H1. apply H3.
Qed.

(* A tática auto nos livra desse trabalho tedioso ao buscar uma sequência de aplicações que prove 
o objetivo: *)

Example auto_example_1' : forall (P Q R: Prop),
  (P -> Q) -> (Q -> R) -> P -> R.
Proof.
  auto.
Qed.

(* A tática auto resolve objetivos que são solucionáveis por qualquer combinação de:

  - intros e

  - apply (de hipóteses do contexto local, por padrão).

Usar auto é sempre ''seguro'', no sentido de que nunca falhará e nunca alterará o estado da prova: 
ou resolve completamente o objetivo atual, ou não faz nada. 

Aqui está um exemplo mais interessante que mostra o poder de auto: *)

Example auto_example_2 : forall P Q R S T U : Prop,
  (P -> Q) ->
  (P -> R) ->
  (T -> R) ->
  (S -> T -> U) ->
  ((P -> Q) -> (P -> S)) ->
  T ->
  P ->
  U.
Proof. auto. Qed.

(* A busca por provas poderia, em princípio, levar um tempo arbitrariamente longo, portanto há 
limites para o quão longe auto buscará por padrão. *)

Example auto_example_3 : forall (P Q R S T U: Prop),
  (P -> Q) ->
  (Q -> R) ->
  (R ->  S) ->
  (S -> T) -> 
  (T -> U) ->
  P ->
  U.
Proof.
  (* Quando não consegue resolver o objetivo, auto não faz nada *)
  auto.
  (* O argumento opcional informa a profundidade da busca (o padrão é 5) *)
  auto 6.
Qed.

(* A tática auto considera as hipóteses no contexto atual juntamente com um banco de dicas (hint 
database) contendo outros lemas e construtores. Alguns fatos comuns sobre igualdade e operadores 
lógicos já vêm instalados no banco de dicas por padrão. *)

Example auto_example_4 : forall P Q R : Prop,
  Q ->
  (Q -> R) ->
  P \/ (Q /\ R).
Proof. auto. Qed.

(* Se quisermos ver quais fatos o auto está usando, podemos usar info_auto em seu lugar. *)

Example auto_example_5 : 2 = 2.
Proof.
  (* auto engloba reflexivity porque eq_refl está no banco
     de dicas. *)
  info_auto.
Qed.

(* Podemos estender o banco de dicas com o teorema t apenas para os fins de uma única aplicação 
de auto escrevendo auto using t. *)

Local Notation "x <= y" := (Peano.le x y) (at level 70, no associativity).

Lemma le_antisym : forall n m: nat, (n <= m /\ m <= n) -> n = m.
Proof. intros. lia. Qed.

Example auto_example_6 : forall n m p : nat,
  (n <= p -> (n <= m /\ m <= n)) ->
  n <= p ->
  n = m.
Proof.
  auto using le_antisym.
Qed.

(* É claro que, em qualquer desenvolvimento específico, provavelmente haverá alguns construtores 
e lemas particulares usados com muita frequência nas provas. Podemos adicioná-los a um banco de 
dicas chamado db escrevendo 

     Create HintDb db. 
     
para criar o banco de dados e, em seguida,

     Hint Resolve T : db. 
     
para adicionar T ao banco de dados, onde T é um teorema de nível superior (top-level) ou um 
construtor de uma proposição definida indutivamente (isto é, qualquer coisa cujo tipo seja uma 
implicação). Dizemos ao auto para usar esse banco de dados escrevendo auto with db. Tecnicamente, 
a criação do banco de dados é opcional; o Rocq o criará automaticamente na primeira vez que 
usarmos Hint. *)

Create HintDb le_db.
Hint Resolve le_antisym : le_db.

Example auto_example_6' : forall n m p : nat,
  (n <= p -> (n <= m /\ m <= n)) ->
  n <= p ->
  n = m.
Proof.
  auto with le_db.
Qed.

(* Como forma abreviada, podemos escrever 

    Hint Constructors c : db.
    
para dizer ao Rocq que faça um Hint Resolve para todos os construtores da definição indutiva de c

Também é necessário às vezes adicionar 

     Hint Unfold d : db. 
     
onde d é um símbolo definido, para que o auto saiba expandir usos de d, possibilitando assim 
novas aplicações de lemas que ele conhece. *)

Definition is_fortytwo x := (x = 42).

Example auto_example_7: forall x,
  (x <= 42 /\ 42 <= x) -> is_fortytwo x.
Proof.
  auto. (* não faz nada *)
Abort.

Hint Unfold is_fortytwo : le_db.

Example auto_example_7' : forall x,
  (x <= 42 /\ 42 <= x) -> is_fortytwo x.
Proof. info_auto with le_db. Qed.

(* A base de dados ''global'' que o auto sempre usa chama-se core. Você pode adicionar suas 
próprias dicas (hints) a ela, mas o manual do Rocq desencoraja isso, preferindo que se utilizem 
bases de dados especializadas para desenvolvimentos específicos. Muitas das bibliotecas 
importantes têm suas próprias bases de dados de dicas que você pode referenciar: arith, bool, 
datatypes (incluindo listas), etc. *)

Example auto_example_8 : forall (n m : nat),
    n + m = m + n.
Proof.
  auto. (* nenhum progresso *)
  info_auto with arith. (* usa Nat.add_comm *)
Qed.

(* Exercício *)
(* Use auto para encurtar ainda mais a sua prova de re_opt_match. Elimine todos os usos de apply, 
removendo assim a necessidade de nomear construtores e lemas específicos sobre expressões 
regulares. O número de linhas do script de prova não diminuirá tanto, porque o auto não 
conseguirá encontrar oportunidades de induction, destruct ou inversion por conta própria.

Dica: novamente, use uma abordagem de baixo para cima (bottom-up). Mantenha a prova sempre 
compilando. Você pode achar mais fácil voltar à prova original, bem longa, e encurtá-la, em vez 
de começar a partir de re_opt_match'; mas qualquer um dos dois caminhos pode funcionar. *)

Create HintDb match_db.
Hint Constructors exp_match : match_db.

Lemma re_opt_match'' : forall T (re: exp_reg T) s,
  s =~ re -> s =~ re_opt re.
Proof.
 intros T re s M.
  induction M
    as [| x'
        | s1 re1 s2 re2 Hmatch1 IH1 Hmatch2 IH2
        | s1 re1 re2 Hmatch IH | s2 re1 re2 Hmatch IH
        | re | s1 s2 re Hmatch1 IH1 Hmatch2 IH2].
  - (* MVazio *) simpl; auto with match_db.
  - (* MChar *) simpl; auto with match_db.
  - (* MConcatenar *) simpl;
    destruct re1; [inversion IH1 | inversion IH1; simpl; destruct re2; repeat (auto) | 
      destruct re2; 
      [inversion IH2 | inversion IH2; rewrite app_nil_r; auto |auto with match_db..]..].
  - (* MUniaoEsquerda *) simpl;
    destruct re1; [inversion IH |destruct re2; [auto with match_db ..]..].
  - (* MUniaoDireita *) simpl;
    destruct re1; [auto |destruct re2; [inversion IH | auto with match_db ..].. ].
 - (* MEstrela0 *) simpl;
    destruct re; auto with match_db.
 - (* MEstrelaConcatenar *) simpl;
   destruct re; [inversion IH1 | inversion IH1; inversion IH2; auto with match_db| 
   auto with match_db..].
Qed.

(* Use auto, lia e quaisquer outras táticas úteis deste capítulo para encurtar a sua prova (ou a 
prova da solução ''oficial'') do exercício do Lema do Bombeamento fraco (weak Pumping Lemma) de 
IndProp. *)

Import Bombeamento.
Create HintDb bomb.
Hint Resolve bombeamento_fraco_char bombeamento_fraco_concatenar bombeamento_fraco_uniao_esquerda
bombeamento_fraco_uniao_direita bombeamento_fraco_estrela_zero 
bombeamento_fraco_estrela_concatenar : bomb.

Local Notation "x <= y" := (le x y) (at level 70, no associativity).

Lemma bombeamento_fraco : forall T (er : exp_reg T) c,
  c =~ er ->
  constante_de_bombeamento er <= length c ->
  exists c1 c2 c3,
    c = c1 ++ c2 ++ c3 /\
    c2 <> [] /\
    forall m, c1 ++ nconc m c2 ++ c3 =~ er.
Proof.
  intros T er c Hmatch.
  induction Hmatch
    as [ | x | c1 er1 c2 er2 Hmatch1 IH1 Hmatch2 IH2
       | c1 er1 er2 Hmatch IH | c2 er1 er2 Hmatch IH
       | er | c1 c2 er Hmatch1 IH1 Hmatch2 IH2 ];
  [intros contra; inversion contra | auto with bomb; assumption..].
Qed.

(* Use auto, lia e quaisquer outras táticas úteis deste capítulo para encurtar a sua prova (ou a 
prova da solução ''oficial'') do exercício do Lema do Bombeamento forte (stronger Pumping Lemma) 
de IndProp. *)

Local Notation "x <= y" := (Peano.le x y) (at level 70, no associativity).
Create HintDb bomb_db.
Hint Constructors exp_match : bomb_db.

Lemma bombeamento : forall T (er : exp_reg T) c,
  c =~ er ->
  constante_de_bombeamento er <= length c ->
  exists c1 c2 c3,
    c = c1 ++ c2 ++ c3 /\
    c2 <> [] /\
    length c1 + length c2 <= constante_de_bombeamento er /\
    forall m, c1 ++ nconc m c2 ++ c3 =~ er.
Proof.
  intros T er c Hmatch.
  induction Hmatch
    as [ | x | c1 er1 c2 er2 Hmatch1 IH1 Hmatch2 IH2
       | c1 er1 er2 Hmatch IH | c2 er1 er2 Hmatch IH
       | er | c1 c2 er Hmatch1 IH1 Hmatch2 IH2 ];
    simpl; intros Hsum.
  - (* MVazio *)
    lia.
  - (* MChar *)
    lia.
  - (* MConcatenar *)
    rewrite length_app in Hsum.
    destruct (Nat.lt_ge_cases (constante_de_bombeamento er1) (length c1))
      as [Hlt | Hge].
    + (* c1 já passa da constante *)
      assert (Hle1 : constante_de_bombeamento er1 <= length c1) by lia.
      destruct (IH1 Hle1) as [a [b [d [Heq [Hne [Hlen Hall]]]]]].
      exists a, b, (d ++ c2).
      repeat split; try assumption; try lia.
      * rewrite Heq; repeat rewrite <- app_assoc; reflexivity.
      * intros m. repeat rewrite app_assoc.
        constructor; [ repeat rewrite <- app_assoc; apply Hall | assumption ].
    + (* c2 alcança a constante *)
      assert (Hle2 : constante_de_bombeamento er2 <= length c2) by lia.
      destruct (IH2 Hle2) as [a [b [d [Heq [Hne [Hlen Hall]]]]]].
      exists (c1 ++ a), b, d.
      repeat split; try assumption.
      * rewrite Heq; repeat rewrite <- app_assoc; reflexivity.
      * rewrite length_app. lia.
      * intros m. rewrite <- app_assoc. constructor; auto with bomb_db.
  - (* MUniaoEsquerda *)
    assert (Hle1 : constante_de_bombeamento er1 <= length c1) by lia.
    destruct (IH Hle1) as [a [b [d [Heq [Hne [Hlen Hall]]]]]].
    exists a, b, d.
    repeat split; try assumption; try lia; auto with bomb_db.
  - (* MUniaoDireita *)
    assert (Hle2 : constante_de_bombeamento er2 <= length c2) by lia.
    destruct (IH Hle2) as [a [b [d [Heq [Hne [Hlen Hall]]]]]].
    exists a, b, d.
    repeat split; try assumption; try lia; auto with bomb_db.
  - (* MEstrela0 *)
    assert (Hmin : 1 <= constante_de_bombeamento er)
      by (induction er; simpl; lia).
    lia.
  - (* MEstrelaConcatenar *)
    destruct (Nat.lt_ge_cases (constante_de_bombeamento er) (length c1))
      as [Hlt | Hge].
    + assert (Hle1 : constante_de_bombeamento er <= length c1) by lia.
      destruct (IH1 Hle1) as [a [b [d [Heq [Hne [Hlen Hall]]]]]].
      exists a, b, (d ++ c2).
      repeat split; try assumption.
      * rewrite Heq; repeat rewrite <- app_assoc; reflexivity.
      * intros m. repeat rewrite app_assoc.
        apply MEstrelaConcatenar; [ repeat rewrite <- app_assoc; apply Hall | assumption ].
    + assert (Hbomb : forall m, nconc m c1 ++ c2 =~ Estrela er)
        by (induction m; simpl; try rewrite <- app_assoc; auto with bomb_db).
      destruct c1 as [ | h c1'].
      * destruct (IH2 Hsum) as [a [b [d [Heq [Hne [Hlen Hall]]]]]].
        exists a, b, d.
        repeat split; simpl; try assumption; auto with bomb_db.
      * exists [], (h :: c1'), c2.
        repeat split; try reflexivity; try discriminate;
          simpl in *; try lia; auto with bomb_db.
Qed.

(*** A variante eauto ***)

(* Existe uma variante de auto (e de outras táticas, como apply) que torna possível adiar a 
instanciação de quantificadores. Para motivar esse recurso, considere novamente este exemplo 
simples: *)

Example trans_example1: forall a b c d,
    a <= b + b * c ->
    (1 + c) * b <= d ->
    a <= d.
Proof.
  intros a b c d H1 H2.
  apply Nat.le_trans with (b + b * c).
    (* ^ Precisamos fornecer o valor intermediário. *)
  - apply H1.
  - simpl in H2. rewrite Nat.mul_comm. apply H2.
Qed.

(* No primeiro passo da prova, tivemos que fornecer explicitamente uma expressão um tanto longa 
para ajudar o Rocq a instanciar um argumento ''oculto'' do construtor le_trans. Isso foi 
necessário porque a definição de le_trans...

  le_trans : ∀ m n o : nat, m ≤ n → n ≤ o → m ≤ o

é quantificada sobre uma variável, n, que não aparece em sua conclusão, então unificar a 
conclusão com o estado do objetivo não ajuda o Rocq a encontrar um valor adequado para essa 
variável. Se omitirmos o with, esse passo falha (Error: Unable to find an instance for the 
variable n).

Já conhecemos uma forma de evitar uma cláusula with explícita, a saber, fornecer H1 como o
(primeiro) argumento explícito para le_trans. Mas aqui está outra forma, usando a tática eapply: *)

Example trans_example1': forall a b c d,
    a <= b + b * c ->
    (1 + c) * b <= d ->
    a <= d.
Proof.
  intros a b c d H1 H2.
  eapply Nat.le_trans. (* 1 *)
  - apply H1. (* 2 *)
  - simpl in H2. rewrite Nat.mul_comm. apply H2.
Qed.

(* A tática eapply H funciona exatamente como apply H, exceto que, após terminar de unificar o 
estado do objetivo com a conclusão de H, ela não se preocupa em verificar se todas as variáveis 
que foram introduzidas no processo receberam valores concretos durante a unificação.

Se você avançar passo a passo pela prova acima, verá que o estado do objetivo na posição 1 
menciona a variável existencial ?n em ambos os subobjetivos gerados. O próximo passo (que nos 
leva à posição 2) substitui ?n por um valor concreto. Quando começamos a trabalhar no segundo 
subobjetivo (posição 3), observamos que a ocorrência de ?n nesse subobjetivo foi substituída pelo 
valor que ela recebeu durante o primeiro subobjetivo.

Várias das táticas que vimos até agora, incluindo exists, constructor e auto, têm variantes e.... Por 
exemplo, aqui está uma prova usando eauto: *)

Example trans_example2: forall a b c d,
    a <= b + b * c ->
    b + b * c <= d ->
    a <= d.
Proof.
  intros a b c d H1 H2.
  info_eauto using Nat.le_trans.
Qed.

(* A tática eauto funciona exatamente como auto, exceto que ela usa eapply em vez de apply.

Dica profissional: pode parecer que, já que eapply e eauto são mais poderosas que apply e auto, 
seria uma boa ideia usá-las o tempo todo. Infelizmente, elas também são bem mais lentas — 
especialmente o eauto. Especialistas em Rocq costumam usar apply e auto na maioria das vezes, 
recorrendo às variantes e apenas quando as variantes comuns não dão conta do recado. *)

(************************************ Ltac: A Linguagem de Táticas *****************************)

(* A maioria das táticas que temos usado é implementada em OCaml, onde podem usar uma API para 
acessar as estruturas internas do Rocq em um nível baixo. Porém, raramente vale a pena ter esse 
trabalho para usuários comuns do Rocq.

O Rocq possui uma linguagem de alto nível chamada Ltac para programar novas táticas no próprio 
Rocq, sem precisar recorrer ao OCaml. Na verdade, já estamos usando Ltac o tempo todo — sempre 
que estamos no modo de prova, estamos escrevendo programas em Ltac. Em sua forma mais básica, 
esses programas são apenas chamadas a táticas embutidas. As construções táticas que aprendemos no 
início deste capítulo também fazem parte do Ltac.

A seguir, vamos ver maneiras de usar o Ltac para reduzir a quantidade de script de prova que 
precisamos escrever por conta própria. *)

(*** Funções Ltac ***)

(* Aqui está um exemplo simples de Ltac: *)

Ltac simpl_and_try tac := simpl; try tac.

(* Isso define uma nova tática chamada simpl_and_try que recebe uma tática tac como argumento e 
é definida como equivalente a simpl; try tac. Agora, escrever ''simpl_and_try reflexivity.'' em 
uma prova será o mesmo que escrever ''simpl; try reflexivity.''. *)

Example sat_ex1 : 1 + 1 = 2.
Proof. simpl_and_try reflexivity. Qed.

Example sat_ex2 : forall (n : nat), 1 - 1 + n + 1 = 1 + n.
Proof. simpl_and_try reflexivity. lia. Qed.

(* É claro que essa pequena tática não é tão útil. Mas ela demonstra que podemos parametrizar 
táticas definidas em Ltac e que seus corpos são, eles próprios, táticas que serão executadas no 
contexto de uma prova. Portanto, Ltac pode ser usada para criar funções sobre táticas.

Para uma tática mais útil, considere estas três provas de Basics e como todas elas são 
estruturalmente semelhantes: *)

Theorem plus_1_neq_0 : forall n : nat,
  (n + 1) =? 0 = false.
Proof.
  intros n. destruct n.
  - reflexivity.
  - reflexivity.
Qed.

Theorem negb_involutive : forall b : bool,
  negb (negb b) = b.
Proof.
  intros b. destruct b.
  - reflexivity.
  - reflexivity.
Qed.

Theorem andb_commutative : forall b c, andb b c = andb c b.
Proof.
  intros b c. destruct b.
  - destruct c.
    + reflexivity.
    + reflexivity.
  - destruct c.
    + reflexivity.
    + reflexivity.
Qed.

(* Podemos fatorar a estrutura comum: 

  - faça um destruct.

  - Para cada ramo, finalize com reflexivity — se possível. *)

Ltac destructpf x :=
  destruct x; try reflexivity.

Theorem plus_1_neq_0' : forall n : nat,
    (n + 1) =? 0 = false.
Proof. intros n; destructpf n. Qed.

Theorem negb_involutive' : forall b : bool,
  negb (negb b) = b.
Proof. intros b; destructpf b. Qed.

Theorem andb_commutative' : forall b c, andb b c = andb c b.
Proof.
  intros b c; destructpf b; destructpf c.
Qed.

(* Exercício *)
(* Reprove o teorema a seguir de Basics, usando apenas intros e destructpf. Você deve ter uma 
prova em um único passo (one-shot proof). *)

Theorem andb3_exchange :
  forall b c d, andb (andb b c) d = andb (andb b d) c.
Proof.
  intros b c d; destructpf b; destructpf c; destructpf d.
Qed.

(* O teorema a seguir de Basics não pode ser provado com destructpf. *)

Theorem andb_true_elim2 : forall b c : bool,
  andb b c = true -> c = true.
Proof.
  intros b c. destruct b eqn:Eb.
  - simpl. intros H. rewrite H. reflexivity.
  - simpl. intros H. destruct c eqn:Ec.
    + reflexivity.
    + rewrite H. reflexivity.
Qed.

(* Descomente a definição de destructpf', abaixo, e defina a sua própria versão melhorada de 
destructpf. Use-a para provar o teorema. *)

(*
Ltac destructpf' x := ...
*) 

Ltac destructpf' x :=
  destruct x; simpl; intros; try reflexivity; try discriminate; try assumption.

(* Sua prova one-shot deve precisar apenas de intros e destructpf'. *)

Theorem andb_true_elim2' : forall b c : bool,
    andb b c = true -> c = true.
Proof.
  intros b c; destructpf' b.
Qed.

(* Verifique novamente se intros e sua nova destructpf' ainda são suficientes para provar este 
teorema anterior — isto é, se sua tática aprimorada é geral o bastante para ainda prová-lo de uma 
só vez (in one shot): *)

Theorem andb3_exchange' :
  forall b c d, andb (andb b c) d = andb (andb b d) c.
Proof.
  intros b c d; destructpf' b; destructpf' c; destructpf' d.
Qed.

(*** Casamento de Padrões em Ltac ***)

(* Aqui está outro padrão comum de prova que vimos em muitas provas simples por indução: *)

Theorem app_nil_r : forall (X : Type) (lst : list X),
    lst ++ [] = lst.
Proof.
  intros X lst. induction lst as [ | h t IHt].
  - reflexivity.
  - simpl. rewrite IHt. reflexivity.
Qed.

(* No ponto em que fazemos a reescrita (rewrite), não podemos simplesmente substituir t e 
eliminá-lo: ele está presente em ambos os lados da igualdade na hipótese indutiva 
IHt : t ++ [] = t. Como podemos selecionar qual hipótese reescrever dentro de uma tática Ltac?

Para resolver esse e outros problemas, a Ltac contém uma tática de casamento de padrões 
(pattern-matching) chamada match goal. Ela nos permite fazer casamento de padrões contra o estado 
da prova (proof state), em vez de contra um programa. *)

Theorem match_ex1 : True.
Proof.
  match goal with
  | [ |- True ] => apply I
  end.
Qed.

(* A sintaxe é semelhante a um match em Gallina (a linguagem de termos do Rocq), mas possui alguns 
recursos novos:

  - A palavra goal aqui é uma palavra-chave, em vez de uma expressão sendo comparada. Ela 
   significa fazer o casamento de padrões contra o estado da prova (proof state), e não contra um 
   termo de programa.

 - Os colchetes ao redor do padrão muitas vezes podem ser omitidos, mas facilitam distinguir 
  visualmente qual parte do código é o padrão.

  - O símbolo turnstile ⊢ (também escrito |-) separa os padrões de hipóteses (se houver algum) do 
    padrão de conclusão. Ele representa a grande linha horizontal exibida pela sua IDE no estado 
    da prova: as hipóteses ficam à esquerda dele, e a conclusão à direita.

  - As hipóteses no padrão não precisam descrever completamente todas as hipóteses presentes no 
    estado da prova. Não há problema em existirem hipóteses adicionais no estado da prova que não 
    correspondam a nenhum dos padrões. O objetivo do match goal é selecionar hipóteses 
    específicas de interesse, em vez de especificar totalmente o estado da prova.

  - O lado direito de um ramo (branch) é uma tática a ser executada, em vez de um termo de 
    programa.

O único ramo acima, portanto, especifica o casamento com um objetivo (goal) cuja conclusão é o 
termo True e cujas hipóteses podem ser quaisquer uma. Se esse casamento ocorrer, ele executará 
apply I. 

Pode haver vários ramos, que são testados em ordem. *)

Theorem match_ex2 : True /\ True.
Proof.
  match goal with
  | [ |- True ] => apply I
  | [ |- True /\ True ] => split; apply I
  end.
Qed.

(* Para ver quais ramos (branches) estão sendo testados, pode ajudar inserir chamadas à tática 
identidade idtac. Ela aceita opcionalmente um argumento para imprimir como informação de 
depuração (debugging). *)

Theorem match_ex2' : True /\ True.
Proof.
  match goal with
  | [ |- True ] => idtac "branch 1"; apply I
  | [ |- True /\ True ] => idtac "branch 2"; split; apply I
  end.
Qed.

(* Apenas o segundo ramo foi testado. O primeiro não casou com o objetivo (goal).

A semântica da tática match goal tem uma grande diferença em relação à semântica do match de 
termos. Neste último, o primeiro padrão que casa é escolhido, e os ramos posteriores nunca são 
considerados. Na verdade, um erro é gerado se for sabido que ramos posteriores são redundantes. *)

Fail Definition redundant_match (n : nat) : nat :=
  match n with
  | x => x
  | 0 => 1
  end.

(* Mas com match goal, se a tática do ramo falhar, o casamento de padrões continua com o próximo 
ramo, até que um ramo tenha sucesso ou que todos os ramos tenham falhado. *)

Theorem match_ex2'' : True /\ True.
Proof.
  match goal with
  | [ |- _ ] => idtac "branch 1"; apply I
  | [ |- True /\ True ] => idtac "branch 2"; split; apply I
  end.
Qed.

(* O primeiro ramo foi testado, mas falhou; em seguida, o segundo ramo foi testado e teve sucesso. 
Se todos os ramos falharem, o match goal falha. *)

Theorem match_ex2''' : True /\ True.
Proof.
  Fail match goal with
  | [ |- _ ] => idtac "branch 1"; apply I
  | [ |- _ ] => idtac "branch 2"; apply I
  end.
Abort.

(* Em seguida, vamos tentar fazer o casamento de padrões contra hipóteses. Podemos vincular (bind) 
o nome de uma hipótese, como com H abaixo, e usar esse nome no lado direito do ramo. *)

Theorem match_ex3 : forall (P : Prop), P -> P.
Proof.
  intros P HP.
  match goal with
  | [ H : _ |- _ ] => apply H
  end.
Qed.

(* O nome real da hipótese é, obviamente, HP, mas o padrão a vincula (binds) como H. Usando idtac, 
podemos até observar o nome real: avançar passo a passo pela prova a seguir faz com que ''HP'' 
seja impresso. *)

Theorem match_ex3' : forall (P : Prop), P -> P.
Proof.
  intros P HP.
  match goal with
  | [ H : _ |- _ ] => idtac H; apply H
  end.
Qed.

(* Continuaremos usando idtac por um tempo para observar o comportamento do match goal, mas 
observe que ele não é necessário para o sucesso da prova em nenhum dos exemplos a seguir.

Se houver múltiplas hipóteses que casam com o padrão, qual delas o Ltac escolhe? Aqui está uma 
grande diferença em relação ao match comum contra termos: o Ltac tentará todos os casamentos 
possíveis até que um tenha sucesso (ou até que todos tenham falhado). *)

Theorem match_ex4 : forall (P Q : Prop), P -> Q -> P.
Proof.
  intros P Q HP HQ.
  match goal with
  | [ H : _ |- _ ] => idtac H; apply H
  end.
Qed.

(* Esse exemplo imprime ''HQ'' seguido de ''HP''. O Ltac primeiro fez o casamento de padrão 
contra a hipótese introduzida mais recentemente, HQ, e tentou aplicá-la. Isso não resolveu o 
objetivo. Então o Ltac retrocede (backtracks) e tenta a próxima hipótese mais recente que casa 
com o padrão, que é HP. Aplicar essa hipótese tem sucesso.

Mas se não houvesse nenhuma hipótese com sucesso, todo o match falharia: *)

Theorem match_ex5 : forall (P Q R : Prop), P -> Q -> R.
Proof.
  intros P Q R HP HQ.
  Fail match goal with
  | [ H : _ |- _ ] => idtac H; apply H
  end.
Abort.

(* Até agora, não temos sido muito exigentes em como combinar hipóteses. O padrão de ' curinga' 
(joker) que usamos combina com tudo. Poderíamos ser mais específicos usando metavariáveis: *)

Theorem match_ex5 : forall (P Q : Prop), P -> Q -> P.
Proof.
  intros P Q HP HQ.
  match goal with
  | [ H : ?X |- ?X ] => idtac H; apply H
  end.
Qed.

(* Observe que desta vez, a única hipótese impressa por idtac é HP. A hipótese HQ está descartada, 
porque não tem a forma ?X ⊢ ?X. 

As ocorrências de ?X nesse padrão são metavariáveis que representam o mesmo termo, que aparece 
tanto como o tipo da hipótese H quanto como a conclusão do objetivo (goal). 

A sintaxe de match goal exige que se use ? para distinguir metavariáveis de outros identificadores 
que podem estar em escopo. No entanto, o ? é usado apenas no padrão (lado esquerdo). No lado 
direito do ramo (da branch), na verdade é necessário remover o ?. 

Agora vimos mais uma diferença entre match goal e match regular contra termos: match goal permite 
que um metavarível seja usado múltiplas vezes em um padrão, cada vez representando o mesmo termo. 
O match regular não permite isso:*)

Fail Definition dup_first_two_elts (lst : list nat) :=
  match lst with
  | x :: x :: _ => true
  | _ => false
  end.

(* O termo técnico para isso é linearidade: o match comum exige que as variáveis de padrão sejam 
lineares, o que significa que elas são usadas apenas uma vez. A tática match goal permite 
metavariáveis não lineares, o que significa que elas podem ser usadas várias vezes em um padrão 
e devem se associar ao mesmo termo em cada ocorrência.

Agora que já vimos um pouco sobre match goal, vamos voltar ao padrão de prova de algumas induções 
simples: *)

Theorem app_nil_r' : forall (X : Type) (lst : list X),
    lst ++ [] = lst.
Proof.
  intros X lst. induction lst as [ | h t IHt].
  - reflexivity.
  - simpl. rewrite IHt. reflexivity.
Qed.

(* Com match goal, podemos automatizar esse padrão de prova: *)

Ltac simple_induction t :=
  induction t; simpl;
  try match goal with
      | [H : _ = _ |- _] => rewrite H
      end;
  reflexivity.

Theorem app_nil_r'' : forall (X : Type) (lst : list X),
    lst ++ [] = lst.
Proof.
  intros X lst. simple_induction lst.
Qed.

(* Isso funciona muito bem! Aqui estão outras duas provas que seguem o mesmo padrão. *)

Theorem add_assoc'' : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof.
  intros n m p. induction n.
  - reflexivity.
  - simpl. rewrite IHn. reflexivity.
Qed.

Theorem add_assoc''' : forall n m p : nat,
    n + (m + p) = (n + m) + p.
Proof.
  intros n m p. simple_induction n.
Qed.

Theorem plus_n_Sm : forall n m : nat,
    S (n + m) = n + (S m).
Proof.
  intros n m. induction n.
  - reflexivity.
  - simpl. rewrite IHn. reflexivity.
Qed.

Theorem plus_n_Sm' : forall n m : nat,
    S (n + m) = n + (S m).
Proof.
  intros n m. simple_induction n.
Qed.

(*** Usando match goal para provar tautologias ***)

(* O código fonte Ltac da intuition pode ser encontrado no repositório GitHub do Rocq em 
theories/Init/Tauto.v. No fundo, é um grande loop que executa match goal para encontrar 
proposições que podem ser aplicadas (apply) e destruídas (destruct).

Vamos construir nosso próprio versão simplificada (''knock off'') de intuition. Eis o começo 
para implicação: *)

Ltac imp_intuition :=
  repeat match goal with
         | [ H : ?P |- ?P ] => apply H
         | [ |- forall _, _ ] => intro
         | [ H1 : ?P -> ?Q, H2 : ?P |- _ ] => apply H1 in H2
         end.

(* Essa tática combina repetidamente com o objetivo até que o match falhe e não avance mais. Em 
cada passo, o match goal faz uma das três coisas:

  - Descobre que a conclusão já está nas hipóteses, neste caso o objetivo é concluído.

  - Descobre que a conclusão é uma quantificação, neste caso ela é introduzida. Como a 
    implicação P → Q é em si uma quantificação ∀ (_ : P), Q, este caso também lida com 
    introdução de implicações.

  - Descobre que duas fórmulas da forma ?P → ?Q e ?P estão nas hipóteses. Esta é a primeira vez 
    que vemos um exemplo de combinar contra duas hipóteses simultaneamente. Observe que o
     metavariável ?P é mais uma vez não-linear: a mesma fórmula deve ocorrer em duas hipóteses 
     diferentes. Neste caso, a tática usa raciocínio forward para transformar a hipótese H2 em 
     ?Q.

Ainda assim já podemos provar muitos teoremas com essa tática: *)

Example imp1 : forall (P : Prop), P -> P.
Proof. imp_intuition. Qed.

Example imp2 : forall (P Q : Prop), P -> (P -> Q) -> Q.
Proof. imp_intuition. Qed.

Example imp3 : forall (P Q R : Prop), (P -> Q -> R) -> (Q -> P -> R).
Proof. imp_intuition. Qed.

(* Suponhamos que estamos adicionando um novo operador lógico: nor, o operador 'negação da 
disjunção' (não ou). *)

Inductive nor (P Q : Prop) :=
| stroke : ~ P -> ~ Q -> nor P Q.

Theorem nor_not_or : forall (P Q : Prop),
    nor P Q -> ~ (P \/ Q).
Proof.
  intros. destruct H. unfold not. intros. destruct H. auto. auto.
Qed.

Theorem nor_comm : forall (P Q : Prop),
    nor P Q <-> nor Q P.
Proof.
  intros P Q. split.
  - intros H. destruct H. apply stroke; assumption.
  - intros H. destruct H. apply stroke; assumption.
Qed.

Theorem nor_not : forall (P : Prop),
    nor P P <-> ~ P.
Proof.
  intros P. split.
  - intros H. destruct H. assumption.
  - intros H. apply stroke; assumption.
Qed.

(* Exercício *)
(* Crie sua própria tática nor_intuition. Ela deve ser capaz de provar automaticamente os três 
teoremas acima — nor_not_and, nor_comm e nor_not. Você não pode usar intuition ou qualquer outro 
solver automatizado em sua solução.

Comece copiando o código de imp_intuition. Então você precisará expandi-lo para lidar com 
conjunções, negações, bi-implicações e nor. *)

Ltac nor_intuition :=
  repeat match goal with
         | [ H : ?P |- ?P ] => apply H
         | [ H : False |- _ ] => destruct H
         | [ |- forall _, _ ] => intro
         | [ H1 : ?P -> _, H2 : ?P |- _ ] => apply H1 in H2
         | [ H1 : ~ ?P, H2 : ?P |- _ ] => destruct (H1 H2)
         | [ |- _ <-> _ ] => split
         | [ |- _ /\ _ ] => split
         | [ H : _ /\ _ |- _ ] => destruct H
         | [ |- nor _ _ ] => apply stroke
         | [ H : nor _ _ |- _ ] => destruct H
         | [ |- ~ _ ] => intro
         end.

Theorem nor_comm' : forall (P Q : Prop),
    nor P Q <-> nor Q P.
Proof.
  nor_intuition.
Qed.

Theorem nor_not' : forall (P : Prop),
    nor P P <-> ~ P.
Proof.
  nor_intuition.
Qed.

Theorem nor_not_and' : forall (P Q : Prop),
    nor P Q -> ~ (P /\ Q).
Proof.
  nor_intuition.
Qed.

(****************************************** Revisão *******************************************)

(* Aprendemos muitos novos recursos e táticas neste capítulo: 

  - try, ;, repeat

  - assumption, contradiction, subst, constructor

  - lia, congruence, intuition

  - auto, eauto, eapply 
  
  - Funções Ltac e match goal *)