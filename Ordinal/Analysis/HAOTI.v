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
    trees, and their heights bound the ranks. *)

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
End certificates.
