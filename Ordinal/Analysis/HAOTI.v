From Stdlib Require Import Arith.
From Stdlib Require Import Lia.
From Stdlib Require Import List.
Import ListNotations.

From Ordinal Require Import Defs.
From Ordinal Require Import Operators.
From Ordinal Require Import BachmannNormal.
From Ordinal Require Import Analysis.SystemTO.
From Ordinal Require Import Analysis.SystemTOTerms.
From Ordinal Require Import Analysis.SystemTOModel.
From Ordinal Require Import Analysis.HowardMeasure.
From Ordinal Require Import Analysis.HowardLowerKit.
From Ordinal Require Import Analysis.HowardLowerCFE.
From Ordinal Require Import Analysis.HowardLowerFam.
From Ordinal Require Import Analysis.HAO.
From Ordinal Require Import Analysis.DialecticaO.
From Ordinal Require Import Analysis.HAODerived.

(** * Provable accessibility in HAO is bounded by the Bachmann–Howard ordinal

    Howard's Theorem 4.2 ("A system of abstract constructive ordinals",
    JSL 37, 1972), in constructive form.  A decidable relation [≺] on the
    numbers is a closed term [rel : N → N → N], with [n ≺ u] when
    [rel n u] reduces to [0].  Following Howard (§1g), "[u] is accessible"
    is expressed in [HAO] by a tree certificate:
    [∃X^O ∀m (FB X m u = 0)], where [FB] is defined by recursion on [X]:
    [FB 0_O m u = 1], and [FB (Sup f) m u] decodes [m] as a pair
    [(n, m')] and, if [n ≺ u], checks [FB (f n) m' n] (otherwise it is
    [0]).

    The order type is replaced by a rank bound, which needs no classical
    reasoning: [Rk u α] says that every [n ≺ u] has [Rk n β] for some
    [β < α], i.e. [u] is accessible with rank at most [α].  Classically,
    [∀u Rk u α] for some [α < BHO] says that the order type of [≺] is
    below the Bachmann–Howard ordinal (a limit).

    [HAO_acc_bound]: if [HAO] proves that every number is accessible, then
    a single [α] below the Bachmann–Howard ordinal bounds all ranks.  The
    certificates extracted by the functional interpretation are closed
    trees, and their heights bound the ranks.

    [HAO_TI_scheme_bound]: the same if [HAO] proves the scheme of
    transfinite induction along [≺].  The instance at accessibility is
    enough, because [HAO] proves accessibility progressive ([prog_acc]):
    a certificate for each predecessor (or [0_O] when there is none, by
    cases on [rel n u]), choice into a sequence [f], and [Sup f].  The
    derivation uses the recursion equations at symbolic arguments
    ([p_oconv]).

    The converse (transfinite induction is provable up to every ordinal
    below the Bachmann–Howard ordinal, Howard's Theorem 4.3) needs a
    well-ordering proof in [ID₁] and is not formalized. *)

Open Scope ord_scope.

(** ** Ranks *)

Local Set Warnings "-register-all".

Inductive Rk (R:nat -> nat -> Prop) (u:nat) (α:Ord) : Prop :=
| Rk_intro : (forall n, R n u -> exists β, β < α /\ Rk R n β) -> Rk R u α.

Lemma Rk_mono R u α α' : Rk R u α -> α ≤ α' -> Rk R u α'.
Proof.
  intros [H] Hα. constructor. intros n Hn. destruct (H n Hn) as [β [Hβ HR]].
  exists β. split; [ eapply ord_lt_le_trans; eauto | exact HR ].
Qed.

(** ** Evaluation to numerals *)

Lemma star_zero_transfer M M' : typing [] M' TN -> star M M' -> star M (num 0) -> star M' (num 0).
Proof.
  intros HT Hs H0. destruct (T_eval _ HT) as [k Hk].
  assert (E := star_num_unique M 0 k H0 (star_trans _ _ _ Hs Hk)). subst k. exact Hk.
Qed.

(** ** The certificate checker *)

Section certificates.
  Variable rel : term.
  Hypothesis Hrel : typing [] rel (TAr TN (TAr TN TN)).

  #[local] Hint Resolve Hrel : closed.

  Definition C3 : ty := TAr TN (TAr TN TN).

  Definition P1m (m:term) : term := pi1 TN TN (ST m).
  Definition P2m (m:term) : term := pi2 TN TN (ST m).

  Lemma wt_P1m Γ m : wt Γ m TN -> wt Γ (P1m m) TN.
  Proof.
    intro H. unfold P1m. apply wt_pi1, wt_iterN; [ exact H | apply typing_wt, typing_STEPP | ].
    unfold tpair. repeat econstructor.
  Qed.

  Lemma wt_P2m Γ m : wt Γ m TN -> wt Γ (P2m m) TN.
  Proof.
    intro H. unfold P2m. apply wt_pi2, wt_iterN; [ exact H | apply typing_wt, typing_STEPP | ].
    unfold tpair. repeat econstructor.
  Qed.

  Lemma P1m_red m : star (P1m (num m)) (num (fst (enum m))).
  Proof. unfold P1m. apply (star_pi1' _ _ _ _ _ _ _ (ST_red m)). Qed.

  Lemma P2m_red m : star (P2m (num m)) (num (snd (enum m))).
  Proof. unfold P2m. apply (star_pi2' _ _ _ _ _ _ _ (ST_red m)). Qed.

  Lemma tsub_P1m ρ m : tsub ρ (P1m m) = P1m (tsub ρ m).
  Proof.
    unfold P1m, pi1, ST, iterN, Kt, tpair. cbn [tsub]. rewrite (typing_closed _ _ typing_STEPP). reflexivity.
  Qed.

  Lemma tsub_P2m ρ m : tsub ρ (P2m m) = P2m (tsub ρ m).
  Proof.
    unfold P2m, pi2, ST, iterN, Kt, tpair. cbn [tsub]. rewrite (typing_closed _ _ typing_STEPP). reflexivity.
  Qed.

  Lemma fvb_P1m j m : fvb j m -> fvb j (P1m m).
  Proof.
    intro H. pose proof (typing_fvb _ _ typing_STEPP j).
    unfold P1m, pi1, ST, iterN, Kt, tpair. cbn [fvb]. tauto.
  Qed.

  Lemma fvb_P2m j m : fvb j m -> fvb j (P2m m).
  Proof.
    intro H. pose proof (typing_fvb _ _ typing_STEPP j).
    unfold P2m, pi2, ST, iterN, Kt, tpair. cbn [fvb]. tauto.
  Qed.

  Definition BASEB : term := Lam TN [] (Lam TN [TN] (num 1)).

  Lemma typing_BASEB : typing [] BASEB C3.
  Proof.
    apply typing_of_wt; [ apply wt_Lam, wt_Lam, typing_wt, typing_num | ].
    unfold BASEB. apply fvb_Lam, fvb_Lam. apply (typing_fvb _ _ (typing_num [] 1)).
  Qed.

  (** [STEPB f r m u = if rel n u = 0 then r n m' n else 0], [(n, m')] the
      pair coded by [m]. *)
  Definition STEPB : term :=
    Lam (TAr TN TO) [] (Lam (TAr TN C3) [TAr TN TO] (Lam TN [TAr TN C3; TAr TN TO]
      (Lam TN [TN; TAr TN C3; TAr TN TO]
        (caseN TN (app TN (app TN rel (P1m (var 1))) (var 0))
           (app TN (app TN (app TN (var 2) (P1m (var 1))) (P2m (var 1))) (P1m (var 1)))
           (Kt TN TN Zc))))).

  Lemma typing_STEPB : typing [] STEPB (GO C3).
  Proof.
    apply typing_of_wt.
    - apply wt_Lam, wt_Lam, wt_Lam, wt_Lam, wt_caseN.
      + econstructor; [ econstructor; [ apply typing_wt, Hrel | apply wt_P1m ] | ]; apply wt_var'; reflexivity.
      + econstructor; [ econstructor; [ econstructor; [ apply wt_var'; reflexivity | ] | ] | ];
          first [ apply wt_P1m | apply wt_P2m ]; apply wt_var'; reflexivity.
      + apply wt_Kt. constructor.
    - unfold STEPB. repeat apply fvb_Lam. apply fvb_caseN.
      + split; [ split; [ apply (typing_fvb _ _ Hrel) | apply fvb_P1m; simpl; lia ] | simpl; lia ].
      + split; [ split; [ split; [ simpl; lia | apply fvb_P1m; simpl; lia ] | apply fvb_P2m; simpl; lia ]
               | apply fvb_P1m; simpl; lia ].
      + simpl. auto.
  Qed.

  Definition FBi (w:term) : term := roapp C3 w BASEB STEPB.

  Definition FBapp (w:term) (m u:nat) : term := app TN (app TN (FBi w) (num m)) (num u).

  Lemma typing_FBi w : typing [] w TO -> typing [] (FBi w) C3.
  Proof. intro H. apply typing_roapp; auto using typing_BASEB, typing_STEPB. Qed.

  Lemma typing_FBapp w m u : typing [] w TO -> typing [] (FBapp w m u) TN.
  Proof.
    intro H. unfold FBapp. econstructor; [ econstructor; [ apply typing_FBi, H | ] | ]; apply typing_num.
  Qed.

  Lemma FBapp_star w w' m u : star w w' -> star (FBapp w m u) (FBapp w' m u).
  Proof. intro H. unfold FBapp, FBi. apply star_app_l, star_app_l, roapp_star, H. Qed.

  Lemma FBapp_ZO m u : star (FBapp ZOc m u) (num 1).
  Proof.
    unfold FBapp, FBi. eapply star_trans; [ apply star_app_l, star_app_l, roapp_ZO | ].
    unfold BASEB. eapply star_trans; [ apply beta2 | ]. rewrite tsub_num. apply star_refl.
  Qed.

  (** One step of the checker at [Sup F], for a predecessor [n ≺ u]. *)
  Lemma FBapp_Sup F m u n m' : typing [] F (TAr TN TO) -> enum m = (n, m') ->
    star (app TN (app TN rel (num n)) (num u)) (num 0) ->
    star (FBapp (SupT F) m u) (FBapp (app TN F (num n)) m' n).
  Proof.
    intros HF Hm Hnu. unfold FBapp, FBi.
    eapply star_trans; [ apply star_app_l, star_app_l, roapp_Sup | ]. unfold rostep, STEPB at 1.
    eapply star_trans; [ apply star_app_l, beta3 | ].
    eapply star_trans; [ apply star_Lam | ].
    rewrite tsub_caseN, tsub_Kt. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
    rewrite !tsub_P1m, !tsub_P2m. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
    rewrite (typing_closed _ _ Hrel).
    assert (H1 : star (P1m (num m)) (num n)) by (pose proof (P1m_red m) as E; rewrite Hm in E; exact E).
    assert (H2 : star (P2m (num m)) (num m')) by (pose proof (P2m_red m) as E; rewrite Hm in E; exact E).
    eapply star_trans.
    { apply star_caseN. eapply star_trans; [ apply star_app_l, star_app_r, H1 | exact Hnu ]. }
    eapply star_trans; [ apply caseN_0 | ].
    eapply star_trans; [ apply star_app_r, H1 | ].
    eapply star_trans; [ apply star_app_l, star_app_r, H2 | ].
    apply star_app_l, star_app_l. eapply star_trans; [ apply star_app_r, H1 | ]. apply rfapp_num.
  Qed.

  Definition Rrel (n u:nat) : Prop := star (app TN (app TN rel (num n)) (num u)) (num 0).

  (** A tree that certifies [u] bounds its rank. *)
  Theorem cert_Rk w : typing [] w TO ->
    forall u, (forall m, star (FBapp w m u) (num 0)) -> Rk Rrel u (term_height w).
  Proof.
    revert w.
    apply (O_ind (fun w => forall u, (forall m, star (FBapp w m u) (num 0)) -> Rk Rrel u (term_height w))).
    - intros w w' Hs Hw IH u H. rewrite <- (term_height_star w w' Hs Hw). apply IH. intro m.
      eapply star_zero_transfer; [ apply typing_FBapp; eapply typing_star; eauto | apply FBapp_star, Hs | apply H ].
    - intros u H. exfalso. pose proof (star_num_unique _ 0 1 (H 0%nat) (FBapp_ZO 0 u)). discriminate.
    - intros F HF IH u H. constructor. intros n Hn.
      exists (term_height (app TN F (num n))). split; [ apply term_height_Sup_lt, HF | ].
      apply IH. intro m'. destruct (enum_onto n m') as [m Hm].
      eapply star_zero_transfer; [ | apply (FBapp_Sup F m u n m' HF Hm Hn) | apply H ].
      apply typing_FBapp. econstructor; [ exact HF | apply typing_num ].
  Qed.

  (** ** The accessibility sentence of [HAO] *)

  Definition FBt : term := Lam TO [] (FBi (var 0)).

  Lemma typing_FBt : typing [] FBt (TAr TO C3).
  Proof.
    apply typing_of_wt.
    - apply wt_Lam, wt_roapp; [ apply wt_var'; reflexivity | apply typing_wt, typing_BASEB
                              | apply typing_wt, typing_STEPB ].
    - unfold FBt, FBi. apply fvb_Lam, fvb_roapp; [ simpl; lia | | ];
        eapply typing_fvb; [ apply typing_BASEB | apply typing_STEPB ].
  Qed.

  Lemma FBt_red w : star (app TO FBt w) (FBi w).
  Proof.
    eapply star_trans; [ apply beta | ]. unfold FBi. rewrite tsub_roapp.
    cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
    rewrite (typing_closed _ _ typing_BASEB), (typing_closed _ _ typing_STEPB). apply star_refl.
  Qed.

  (** [∀u ∃X^O ∀m (FB X m u = 0)]: every number is accessible. *)
  Definition accMatrix : tm := app TN (app TN (app TO FBt (tv 1)) (tv 0)) (tv 2).
  Definition AccAll : form := All sN (Ex sO (All sN (Eq accMatrix tz))).

  Lemma wt_accMatrix Δ : wsort (scons sN (scons sO (scons sN Δ))) accMatrix sN.
  Proof.
    unfold wsort, accMatrix.
    econstructor; [ econstructor; [ econstructor; [ apply typing_wt, typing_FBt | ] | ] | ];
      apply wt_var'; reflexivity.
  Qed.

  Theorem HAO_acc_bound Δ : HAO Δ [] AccAll ->
    exists α, α < BachmannHoward /\ forall u, Rk Rrel u α.
  Proof.
    intro H.
    destruct (HAO_sound Δ [] AccAll H (Forall_nil _)) as [t [s [Ht [_ HR]]]].
    set (ns := fun j => zero (sty (Δ j))).
    assert (Hn : Ns Δ ns) by (intro j; apply typing_zero).
    set (T := tsub ns t).
    assert (HT : typing [] T (TAr TN (TPr TO (TAr TN TN))))
      by (apply (inst_t [] t _ [] ns Ht (Forall2_nil _) Hn)).
    (* the certificates *)
    set (Gt := fun u => pi1 TO (TAr TN TN) (app TN T (num u))).
    assert (HGt : forall u, typing [] (Gt u) TO).
    { intro u. apply typing_pi1. econstructor; [ exact HT | apply typing_num ]. }
    assert (Hcert : forall u m, star (FBapp (Gt u) m u) (num 0)).
    { intros u m.
      set (y := tpair TN (TPr TN TN) (num u) (tpair TN TN (num m) Zc)).
      assert (Hy : typing [] y (TPr TN (TPr TN TN))).
      { unfold y, tpair. repeat (econstructor; try apply typing_num). }
      assert (HD := HR [] y ns (Forall2_nil _) Hy Hn ltac:(intros i B HB; destruct i; discriminate)).
      change (tsub (prepend [] ns) t) with T in HD.
      apply D_all in HD. apply D_ex in HD. apply D_all in HD.
      set (u3 := pi1 TN (TPr TN TN) y) in HD.
      set (X3 := pi1 TO (TAr TN TN) (app TN T u3)) in HD.
      set (m3 := pi1 TN TN (pi2 TN (TPr TN TN) y)) in HD.
      assert (Hu3 : typing [] u3 TN) by (apply typing_pi1, Hy).
      assert (HX3 : typing [] X3 TO) by (apply typing_pi1; econstructor; [ exact HT | exact Hu3 ]).
      assert (Hm3 : typing [] m3 TN) by (apply typing_pi1, typing_pi2, Hy).
      assert (Hns3 : Ns (scons sN (scons sO (scons sN Δ))) (prepend [m3] (prepend [X3] (prepend [u3] ns)))).
      { apply (Ns_cons _ sN); [ exact Hm3 | ]. apply (Ns_cons _ sO); [ exact HX3 | ].
        apply (Ns_cons _ sN); [ exact Hu3 | exact Hn ]. }
      apply (D_eq _ _ _ _ _ _ Hns3 (wt_accMatrix Δ) ltac:(constructor)) in HD.
      destruct HD as [k [Hk Hz]]. change (star (num 0) (num k)) in Hz. apply star_from_num, num_inj in Hz. subst k.
      unfold tr, accMatrix, tv in Hk. cbn [tsub prepend] in Hk. rewrite (typing_closed _ _ typing_FBt) in Hk.
      eapply star_zero_transfer; [ apply typing_FBapp, HGt | | exact Hk ].
      assert (Eu : star u3 (num u)) by apply star_pi1.
      unfold FBapp. apply star_app; [ apply star_app; [ | ] | exact Eu ].
      - eapply star_trans; [ apply FBt_red | ]. unfold FBi. apply roapp_star.
        unfold X3, Gt. apply star_app_r, star_app_r, Eu.
      - unfold m3. eapply star_trans; [ apply star_app_r, star_pi2 | apply star_pi1 ]. }
    (* a uniform bound *)
    set (G := COMP TN (TPr TO (TAr TN TN)) TO (P1c TO (TAr TN TN)) T).
    assert (HG : typing [] G (TAr TN TO)) by (apply typing_COMP; [ constructor | exact HT ]).
    exists (term_height (SupT G)). split; [ apply height_below_BHO, typing_SupT, HG | ].
    intro u. apply Rk_mono with (term_height (Gt u)); [ apply cert_Rk; [ apply HGt | apply Hcert ] | ].
    apply ord_lt_le.
    rewrite (term_height_star (app TN G (num u)) (Gt u)); [ apply term_height_Sup_lt, HG | | ].
    - apply COMP_red.
    - econstructor; [ exact HG | apply typing_num ].
  Qed.

  (** ** Transfinite induction for [≺] (part b)

      [TIF A] is the scheme of transfinite induction along [≺] for the
      formula [A] (free variable [0]): progressiveness implies [∀u A(u)].
      Its instance at [Acc] gives [AccAll], since [Acc] is provably
      progressive ([prog_acc]: choice and [Sup] build the certificate). *)

  Definition Rt (x y:tm) : tm := app TN (app TN rel x) y.
  Definition FBA (X m u:tm) : tm := app TN (app TN (app TO FBt X) m) u.
  Definition Acc : form := Ex sO (All sN (Eq accMatrix tz)).

  Definition subn : nat -> tm := fun i => match i with O => tv 0 | S i => tv (S (S i)) end.

  Definition Prog (A:form) : form :=
    All sN (Imp (All sN (Imp (Eq (Rt (tv 0) (tv 1)) tz) (fsubst subn A))) A).

  Definition TIF (A:form) : form := Imp (Prog A) (All sN A).

  Definition aBr (f p q:tm) : tm := app TN (app TN (FBi (app TN f p)) q) p.
  Definition bBr : tm := Kt TN TN Zc.

  (** The checker at [Sup f], at a symbolic [m]. *)
  Lemma tsub_FBi ρ w : tsub ρ (FBi w) = FBi (tsub ρ w).
  Proof.
    unfold FBi. rewrite tsub_roapp, (typing_closed _ _ typing_BASEB), (typing_closed _ _ typing_STEPB).
    reflexivity.
  Qed.

  Lemma tsub_aBr ρ f p q : tsub ρ (aBr f p q) = aBr (tsub ρ f) (tsub ρ p) (tsub ρ q).
  Proof. unfold aBr. cbn [tsub]. rewrite tsub_FBi. reflexivity. Qed.

  Lemma tsub_bBr ρ : tsub ρ bBr = bBr.
  Proof. reflexivity. Qed.

  Definition HypH : form :=
    All sN (Imp (Eq (app TN (app TN rel (var 0)) (var 1)) Zc)
             (Ex sO (All sN (Eq (app TN (app TN (app TO FBt (var 1)) (var 0)) (var 2)) Zc)))).
  Definition Bf : form :=
    Imp (Eq (app TN (app TN rel (var 1)) (var 2)) Zc)
        (All sN (Eq (app TN (app TN (app TO FBt (var 1)) (var 0)) (var 2)) Zc)).

  Ltac fs1 :=
    unfold HypH, Bf, sub1, fshift, Acc, accMatrix, subn, Rt, FBA, tv, ts, tz, tzO, tsup in *;
    cbn [fsubst tsubst tsub up inst1 shift_sub ac_sub map tv] in *;
    unfold shift_sub, tv, tsubst in *; cbn [tsub] in *;
    rewrite ?(typing_closed _ _ Hrel), ?(typing_closed _ _ typing_FBt),
      ?tsub_P1m, ?tsub_P2m, ?tsub_caseN, ?tsub_Kt, ?tsub_aBr, ?tsub_bBr in *.

  Ltac fs := fs1; fs1; fs1.

  Lemma wt_FBi Γ w : wt Γ w TO -> wt Γ (FBi w) C3.
  Proof. intro H. apply wt_roapp; [ exact H | apply typing_wt, typing_BASEB | apply typing_wt, typing_STEPB ]. Qed.

  Ltac ws :=
    unfold wsort, FBA, Rt, tv, ts, tz, tzO, tsup, shift_sub, tsubst in *;
    cbn [tsub inst1 up subn] in *; unfold tv, shift_sub in *; cbn [tsub] in *;
    rewrite ?(typing_closed _ _ Hrel), ?(typing_closed _ _ typing_FBt), ?tsub_P1m, ?tsub_P2m in *;
    repeat match goal with
      | |- wt _ (var _) _ => apply wt_var'; reflexivity
      | |- wt _ rel _ => apply typing_wt, Hrel
      | |- wt _ FBt _ => apply typing_wt, typing_FBt
      | |- wt _ (P1m _) _ => apply wt_P1m
      | |- wt _ (P2m _) _ => apply wt_P2m
      | |- wt _ (FBi _) _ => apply wt_FBi
      | |- wt _ (caseN _ _ _ _) _ => apply wt_caseN
      | |- wt _ (Kt _ _ _) _ => apply wt_Kt
      | |- wt _ Zc _ => constructor
      | |- wt _ ZOc _ => constructor
      | |- wt _ Suc _ => constructor
      | |- wt _ Supc _ => constructor
      | |- wt _ (app _ _ _) _ => econstructor
      end.

  Lemma conv_FBA_Sup f m u : ostar (FBA (tsup f) m u)
    (caseN TN (Rt (P1m m) u) (aBr f (P1m m) (P2m m)) bBr).
  Proof.
    unfold FBA, tsup. eapply ostar_trans.
    { apply ostar_app_l, ostar_app_l, ostar_of_star, FBt_red. }
    unfold FBi at 1. eapply ostar_trans.
    { apply ostar_app_l, ostar_app_l, ostar_of_star, roapp_Sup. }
    unfold rostep, STEPB at 1. eapply ostar_trans.
    { apply ostar_of_star. eapply star_trans; [ apply star_app_l, beta3 | apply star_Lam ]. }
    rewrite tsub_caseN, tsub_Kt. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
    rewrite !tsub_P1m, !tsub_P2m. cbn [tsub ins Nat.ltb Nat.leb Nat.eqb pred].
    rewrite (typing_closed _ _ Hrel).
    unfold caseN, aBr, bBr, Rt. apply ostar_app_l, ostar_app_r.
    apply ostar_app_l, ostar_app_l, ostar_one, os_RF.
  Qed.

  Lemma conv_case0 a b : ostar (caseN TN Zc a b) a.
  Proof. apply ostar_of_star, caseN_0. Qed.

  Lemma conv_caseS j a : ostar (caseN TN (app TN Suc j) a bBr) Zc.
  Proof.
    unfold caseN, bBr, KK, Kt. eapply ostar_step; [ apply os_RS | ].
    apply ostar_of_star.
    eapply star_step; [ apply st_l, st_S | ].
    eapply star_step; [ apply st_l, st_l, st_K | ].
    eapply star_step; [ apply st_K | ].
    apply star_one, st_K.
  Qed.

  Lemma h_case_congr Δ Γ z z' a b : wsort Δ z sN -> wsort Δ a sN -> wsort Δ b (TAr TN sN) ->
    prov Δ Γ (Eq z z') -> prov Δ Γ (Eq (caseN TN z a b) (caseN TN z' a b)).
  Proof.
    intros Hz Ha Hb H.
    assert (E : forall r, tsubst (inst1 r) (caseN TN (var 0) (tsubst shift_sub a) (tsubst shift_sub b))
                          = caseN TN r a b).
    { intro r. unfold tsubst. rewrite tsub_caseN. fold tsubst. rewrite !tsub_inst1_shift. reflexivity. }
    rewrite <- (E z), <- (E z'). apply h_congr; [ | exact Hz | exact H ].
    unfold wsort in *. apply wt_caseN; [ apply wt_var'; reflexivity | | ];
      apply (wsort_shift Δ sN); assumption.
  Qed.

  Lemma prog_acc Δ : prov Δ [] (Prog Acc).
  Proof.
    unfold Prog. apply p_allI. cbn [map].
    apply p_impI; [ fs; repeat split; ws | ].
    fs. change (prov (scons sN Δ) [HypH] (Ex sO (All sN (Eq (app TN (app TN (app TO FBt (var 1)) (var 0)) (var 2)) Zc)))).
    set (Δ1 := scons sN Δ).
    (* Step 1: every predecessor has a certificate, or anything does *)
    assert (HL1 : prov Δ1 [HypH] (All sN (Ex sO Bf))).
    { apply p_allI. cbn [map]. fs.
      apply (p_orE _ _ (Eq (app TN (app TN rel (var 0)) (var 1)) Zc)
               (Ex sN (Eq (tsubst shift_sub (app TN (app TN rel (var 0)) (var 1))) (ts (tv 0))))).
      { apply h_cases. ws. }
      - (* [n ≺ u]: use the hypothesis *)
        assert (HA : prov (scons sN Δ1) [Eq (app TN (app TN rel (var 0)) (var 1)) Zc;
                   All sN (Imp (Eq (app TN (app TN rel (var 0)) (var 2)) Zc)
                     (Ex sO (All sN (Eq (app TN (app TN (app TO FBt (var 1)) (var 0)) (var 2)) Zc))))]
                   (Ex sO (All sN (Eq (app TN (app TN (app TO FBt (var 1)) (var 0)) (var 2)) Zc)))).
        { eapply p_impE; [ | apply p_hyp; left; reflexivity ].
          eapply (h_allE _ _ sN _ (var 0)); [ ws | apply p_hyp; right; left; reflexivity | ].
          fs. reflexivity. }
        eapply p_exE; [ fs; exact HA | ]. fs.
        apply (h_exI _ _ sO _ (var 0)); [ ws | fs; repeat split; ws | ].
        fs. apply p_impI; [ fs; repeat split; ws | ]. apply p_hyp. right; left. reflexivity.
      - (* otherwise: [0_O], and the premise is absurd *)
        eapply p_exE; [ apply p_hyp; left; reflexivity | ]. fs.
        apply (h_exI _ _ sO _ ZOc); [ ws | fs; repeat split; ws | ].
        fs. apply p_impI; [ fs; repeat split; ws | ].
        apply p_botE; [ fs; repeat split; ws | ].
        eapply p_impE; [ apply (p_succ_ne _ _ (var 0)); ws | ].
        apply (h_trans _ _ _ (app TN (app TN rel (var 1)) (var 2))); [ ws | | apply p_hyp; left; reflexivity ].
        apply h_sym; [ ws | ]. apply p_hyp. right; left. reflexivity. }
    (* Step 2: choice gives a sequence of certificates *)
    assert (HL2 : prov Δ1 [HypH] (Ex (TAr sN sO) (All sN (fsubst (ac_sub sN) Bf)))).
    { eapply p_impE; [ apply p_ac; fs; repeat split; ws | exact HL1 ]. }
    eapply p_exE; [ exact HL2 | ]. fs.
    (* Step 3: [Sup f] certifies [u] *)
    apply (h_exI _ _ sO _ (app (TAr TN TO) Supc (var 0))); [ ws | fs; repeat split; ws | ].
    fs. apply p_allI. cbn [map]. fs.
    (* m = var 0, f = var 1, u = var 2 *)
    set (Δ3 := scons sN (scons (TAr sN sO) Δ1)).
    apply (h_trans _ _ _ (caseN TN (Rt (P1m (var 0)) (var 2)) (aBr (var 1) (P1m (var 0)) (P2m (var 0))) bBr));
      [ ws | apply h_conv; [ ws | unfold aBr, bBr; ws | apply conv_FBA_Sup ] | ].
    apply (p_orE _ _ (Eq (Rt (P1m (var 0)) (var 2)) Zc)
             (Ex sN (Eq (tsubst shift_sub (Rt (P1m (var 0)) (var 2))) (ts (tv 0))))).
    { apply h_cases. ws. }
    - (* the predecessor is certified by the branch [f n] *)
      assert (E3 : prov Δ3 [Eq (Rt (P1m (var 0)) (var 2)) Zc;
                     All sN (Imp (Eq (app TN (app TN rel (var 0)) (var 3)) Zc)
                       (All sN (Eq (app TN (app TN (app TO FBt (app sN (var 3) (var 1))) (var 0)) (var 1)) Zc)));
                     All sN (Imp (Eq (app TN (app TN rel (var 0)) (var 3)) Zc)
                       (Ex sO (All sN (Eq (app TN (app TN (app TO FBt (var 1)) (var 0)) (var 2)) Zc))))]
                     (Eq (FBA (app sN (var 1) (P1m (var 0))) (P2m (var 0)) (P1m (var 0))) Zc)).
      { eapply (h_allE _ _ sN _ (P2m (var 0))).
        - ws.
        - eapply p_impE; [ | apply p_hyp; left; reflexivity ].
          eapply (h_allE _ _ sN _ (P1m (var 0))); [ ws | apply p_hyp; right; left; reflexivity | ].
          fs. reflexivity.
        - fs. reflexivity. }
      apply (h_trans _ _ _ (caseN TN Zc (aBr (var 1) (P1m (var 0)) (P2m (var 0))) bBr));
        [ unfold aBr, bBr; ws | apply h_case_congr; [ ws | unfold aBr; ws | unfold bBr; ws | apply p_hyp; left; reflexivity ] | ].
      apply (h_trans _ _ _ (aBr (var 1) (P1m (var 0)) (P2m (var 0))));
        [ unfold aBr, bBr; ws | apply h_conv; [ unfold aBr, bBr; ws | unfold aBr; ws | apply conv_case0 ] | ].
      apply (h_trans _ _ _ (FBA (app sN (var 1) (P1m (var 0))) (P2m (var 0)) (P1m (var 0))));
        [ unfold aBr; ws | | exact E3 ].
      apply h_sym; [ ws | ]. apply h_conv; [ ws | unfold aBr; ws | ].
      unfold FBA, aBr. apply ostar_app_l, ostar_app_l, ostar_of_star, FBt_red.
    - (* no predecessor: the checker answers 0 *)
      eapply p_exE; [ apply p_hyp; left; reflexivity | ]. fs.
      apply (h_trans _ _ _ (caseN TN (app TN Suc (var 0)) (aBr (var 2) (P1m (var 1)) (P2m (var 1))) bBr));
        [ unfold aBr, bBr; ws | apply h_case_congr; [ ws | unfold aBr; ws | unfold bBr; ws | ] | ].
      + apply p_hyp. left. fs. reflexivity.
      + apply h_conv; [ unfold aBr, bBr; ws | ws | apply conv_caseS ].
  Qed.

  (** If [HAO] proves transfinite induction along [≺] for the formula
      [Acc], all ranks are bounded below the Bachmann–Howard ordinal. *)
  Theorem HAO_TI_bound Δ : HAO Δ [] (TIF Acc) ->
    exists α, α < BachmannHoward /\ forall u, Rk Rrel u α.
  Proof.
    intro H. apply (HAO_acc_bound Δ). exact (p_impE _ _ _ _ H (prog_acc Δ)).
  Qed.

  (** In particular if [HAO] proves the scheme of transfinite induction
      along [≺] (Howard's Theorem 4.2, upper half). *)
  Corollary HAO_TI_scheme_bound Δ : (forall A, wf (scons sN Δ) A -> HAO Δ [] (TIF A)) ->
    exists α, α < BachmannHoward /\ forall u, Rk Rrel u α.
  Proof.
    intro H. apply (HAO_TI_bound Δ), H. unfold Acc, accMatrix. simpl. repeat split; ws.
  Qed.
End certificates.
