import ConstructiveOrdinals.Analysis.HowardLowerCFE
import ConstructiveOrdinals.Analysis.HowardLowerFam
import ConstructiveOrdinals.Bachmann.Assoc

/-!
# Index trees as codes

Port of `Ordinal/Analysis/HowardLowerCodes.v`.

A node of an index tree is read through its children only: the small
children, and the Ω-families, read at the heights of closed terms. For a result
type `R`, a family is a pair of a small family `N → R` and a big family
`N → O → R`; an algebra builds a result from a family, and a code maps every
algebra to the family of results of the children of the tree. A code
represents a tree when, for every relation `ρ` closed under reduction and
downward closed under `bsub`, and every algebra respecting `ρ`, the family
covers the children of the tree.
-/

namespace ConstructiveOrdinals.HowardLower

open Ordinal Bachmann SystemTO Ty Term

/-- Rocq: `Analysis.HowardLowerCodes.FamR`. -/
def FamR (R : Ty) : Ty := TPr (TAr TN R) (TAr TN (TAr TO R))
/-- Rocq: `Analysis.HowardLowerCodes.AlgR`. -/
def AlgR (R : Ty) : Ty := TAr (FamR R) R
/-- Rocq: `Analysis.HowardLowerCodes.KC`. -/
def KC (R : Ty) : Ty := TAr (AlgR R) (FamR R)

/-- A closed inhabitant of every type. Rocq: `Analysis.HowardLowerCodes.inh`. -/
def inh : Ty → Term
  | TN => Zc
  | TO => ZOc
  | TAr A B => Kt B A (inh B)
  | TPr A B => tpair A B (inh A) (inh B)

/-- Rocq: `Analysis.HowardLowerCodes.typing_inh`. -/
theorem typing_inh : ∀ A, Typing [] (inh A) A
  | TN => .Z
  | TO => .ZO
  | TAr _ B => .app _ _ _ _ (.K _ _) (typing_inh B)
  | TPr A B => .app _ _ _ _ (.app _ _ _ _ (.P _ _) (typing_inh A)) (typing_inh B)

/-- Rocq: `Analysis.HowardLowerCodes.smallF`. -/
def smallF (R : Ty) (fam : Term) : Term := pi1 (TAr TN R) (TAr TN (TAr TO R)) fam
/-- Rocq: `Analysis.HowardLowerCodes.bigF`. -/
def bigF (R : Ty) (fam : Term) : Term := pi2 (TAr TN R) (TAr TN (TAr TO R)) fam

/-! ## Relations and representation -/

/-- Rocq: `Analysis.HowardLowerCodes.starclosed`. -/
def starclosed (R : Ty) (ρ : Term → BOrd.{0} → Prop) : Prop :=
  ∀ M M' T, Star M M' → Typing [] M R → ρ M' T → ρ M T

/-- Rocq: `Analysis.HowardLowerCodes.bsubclosed`. -/
def bsubclosed (ρ : Term → BOrd.{0} → Prop) : Prop := ∀ r T T', bsub T' T → ρ r T → ρ r T'

/-- Rocq: `Analysis.HowardLowerCodes.good`. -/
def good (R : Ty) (ρ : Term → BOrd.{0} → Prop) : Prop := starclosed R ρ ∧ bsubclosed ρ

/-- Rocq: `Analysis.HowardLowerCodes.covers`. -/
def covers (R : Ty) (ρ : Term → BOrd.{0} → Prop) (fam : Term) (T : BOrd.{0}) : Prop :=
  (∀ a : bsmall T, ∃ n, ρ (app TN (smallF R fam) (num n)) (bsmallSz T a)) ∧
  (∀ c : bbig T, ∃ n, ∀ u, Typing [] u TO →
    ρ (app TO (app TN (bigF R fam) (num n)) u) (bbigSz T c (term_height u)))

/-- Rocq: `Analysis.HowardLowerCodes.respects`. -/
def respects (R : Ty) (ρ : Term → BOrd.{0} → Prop) (a : Term) : Prop :=
  ∀ fam T, Typing [] fam (FamR R) → covers R ρ fam T → ρ (app (FamR R) a fam) T

/-- Rocq: `Analysis.HowardLowerCodes.rep`. -/
def rep (R : Ty) (κ : Term) (T : BOrd.{0}) : Prop :=
  Typing [] κ (KC R) ∧
  ∀ ρ a, good R ρ → Typing [] a (AlgR R) → respects R ρ a → covers R ρ (app (AlgR R) κ a) T

/-- Rocq: `Analysis.HowardLowerCodes.typing_smallF`. -/
theorem typing_smallF {R : Ty} {fam : Term} (H : Typing [] fam (FamR R)) :
    Typing [] (smallF R fam) (TAr TN R) := typing_pi1 H

/-- Rocq: `Analysis.HowardLowerCodes.typing_bigF`. -/
theorem typing_bigF {R : Ty} {fam : Term} (H : Typing [] fam (FamR R)) :
    Typing [] (bigF R fam) (TAr TN (TAr TO R)) := typing_pi2 H

/-- Rocq: `Analysis.HowardLowerCodes.covers_star`. -/
theorem covers_star {R : Ty} {ρ : Term → BOrd.{0} → Prop} {fam fam' : Term} {T : BOrd.{0}} (Hρ : good R ρ)
    (Hred : Star fam fam') (Hf : Typing [] fam (FamR R)) (H : covers R ρ fam' T) : covers R ρ fam T :=
  ⟨fun x => let ⟨n, Hn⟩ := H.1 x
    ⟨n, Hρ.1 _ _ _ (star_app_l _ _ (star_app_r _ _ Hred)) (.app _ _ _ _ (typing_smallF Hf) (typing_num [] n)) Hn⟩,
   fun c => let ⟨n, Hn⟩ := H.2 c
    ⟨n, fun u Hu => Hρ.1 _ _ _ (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ Hred)))
      (.app _ _ _ _ (.app _ _ _ _ (typing_bigF Hf) (typing_num [] n)) Hu) (Hn u Hu)⟩⟩

/-- Rocq: `Analysis.HowardLowerCodes.covers_bsub`. -/
theorem covers_bsub {R : Ty} {ρ : Term → BOrd.{0} → Prop} {fam : Term} {T T' : BOrd.{0}} (Hρ : good R ρ)
    (HT : bsub T' T) (H : covers R ρ fam T) : covers R ρ fam T' :=
  ⟨fun x => let ⟨y, Hy⟩ := bsub_small _ _ HT x
    let ⟨n, Hn⟩ := H.1 y
    ⟨n, Hρ.2 _ _ _ Hy Hn⟩,
   fun c => let ⟨d, Hd⟩ := bsub_big _ _ HT c
    let ⟨n, Hn⟩ := H.2 d
    ⟨n, fun u Hu => Hρ.2 _ _ _ (Hd _) (Hn u Hu)⟩⟩

/-- Rocq: `Analysis.HowardLowerCodes.rep_bsub`. -/
theorem rep_bsub {R : Ty} {κ : Term} {T T' : BOrd.{0}} (H : rep R κ T) (HT : bsub T' T) : rep R κ T' :=
  ⟨H.1, fun ρ a Hρ Ha Hr => covers_bsub Hρ HT (H.2 ρ a Hρ Ha Hr)⟩

/-- Rocq: `Analysis.HowardLowerCodes.rep_star`. -/
theorem rep_star {R : Ty} {κ κ' : Term} {T : BOrd.{0}} (Hs : Star κ κ') (Hκ : Typing [] κ (KC R))
    (H : rep R κ' T) : rep R κ T :=
  ⟨Hκ, fun ρ a Hρ Ha Hr => covers_star Hρ (star_app_l _ _ Hs) (.app _ _ _ _ Hκ Ha) (H.2 ρ a Hρ Ha Hr)⟩

/-- Folding a code with a respecting algebra. Rocq: `Analysis.HowardLowerCodes.rep_fold`. -/
theorem rep_fold {R : Ty} {κ : Term} {T : BOrd.{0}} {ρ : Term → BOrd.{0} → Prop} {a : Term} (H : rep R κ T)
    (Hρ : good R ρ) (Ha : Typing [] a (AlgR R)) (Hr : respects R ρ a) :
    ρ (app (FamR R) a (app (AlgR R) κ a)) T :=
  Hr _ _ (.app _ _ _ _ H.1 Ha) (H.2 ρ a Hρ Ha Hr)

/-! ## Codes of trees without children, nodes, joins and suprema -/

/-- Rocq: `Analysis.HowardLowerCodes.KZERO`. -/
def KZERO (R : Ty) : Term := Kt (FamR R) (AlgR R) (inh (FamR R))

/-- Rocq: `Analysis.HowardLowerCodes.typing_KZERO`. -/
theorem typing_KZERO (R : Ty) : Typing [] (KZERO R) (KC R) := .app _ _ _ _ (.K _ _) (typing_inh _)

/-- Rocq: `Analysis.HowardLowerCodes.rep_empty`. -/
theorem rep_empty (R : Ty) {T : BOrd.{0}} (H1 : bsmall T → False) (H2 : bbig T → False) : rep R (KZERO R) T :=
  ⟨typing_KZERO R, fun _ _ _ _ _ => ⟨fun x => (H1 x).elim, fun c => (H2 c).elim⟩⟩

/-- Rocq: `Analysis.HowardLowerCodes.KsT`. -/
def KsT (R : Ty) : Ty := TAr TN (KC R)
/-- Rocq: `Analysis.HowardLowerCodes.KbT`. -/
def KbT (R : Ty) : Ty := TAr TN (TAr TO (KC R))

/-- `NODE Ks Kb a = (n ↦ a (Ks n a), n u ↦ a (Kb n u a))`. Rocq: `Analysis.HowardLowerCodes.NODE`. -/
def NODE (R : Ty) : Term :=
  Lam (KsT R) [] (Lam (KbT R) [KsT R] (Lam (AlgR R) [KbT R, KsT R]
    (tpair (TAr TN R) (TAr TN (TAr TO R))
      (Lam TN [AlgR R, KbT R, KsT R]
        (app (FamR R) (var 1) (app (AlgR R) (app TN (var 3) (var 0)) (var 1))))
      (Lam TN [AlgR R, KbT R, KsT R] (Lam TO [TN, AlgR R, KbT R, KsT R]
        (app (FamR R) (var 2) (app (AlgR R) (app TO (app TN (var 3) (var 1)) (var 0)) (var 2))))))))

/-- Rocq: `Analysis.HowardLowerCodes.typing_NODE`. -/
theorem typing_NODE (R : Ty) : Typing [] (NODE R) (TAr (KsT R) (TAr (KbT R) (KC R))) :=
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_tpair
    (wt_Lam (.app _ _ _ _ (wt_var' rfl) (.app _ _ _ _ (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl)) (wt_var' rfl))))
    (wt_Lam (wt_Lam (.app _ _ _ _ (wt_var' rfl)
      (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl)) (wt_var' rfl)) (wt_var' rfl)))))))))
    (by unfold NODE; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.NODEi`. -/
def NODEi (R : Ty) (Ks Kb : Term) : Term := app (KbT R) (app (KsT R) (NODE R) Ks) Kb

/-- Rocq: `Analysis.HowardLowerCodes.typing_NODEi`. -/
theorem typing_NODEi {R : Ty} {Ks Kb : Term} (H1 : Typing [] Ks (KsT R)) (H2 : Typing [] Kb (KbT R)) :
    Typing [] (NODEi R Ks Kb) (KC R) :=
  .app _ _ _ _ (.app _ _ _ _ (typing_NODE R) H1) H2

/-- Rocq: `Analysis.HowardLowerCodes.NODE_small`. -/
theorem NODE_small (R : Ty) (Ks Kb a : Term) (n : Nat) :
    Star (app TN (smallF R (app (AlgR R) (NODEi R Ks Kb) a)) (num n))
      (app (FamR R) a (app (AlgR R) (app TN Ks (num n)) a)) :=
  star_trans (star_app_l _ _ (star_app_r _ _ (beta3 _ _ _ _ _ _ _ _ _ _)))
    (star_trans (star_app_l _ _ (star_pi1 _ _ _ _ _ _)) (star_Lam _ _ _ _ _ _))

/-- Rocq: `Analysis.HowardLowerCodes.NODE_big`. -/
theorem NODE_big (R : Ty) (Ks Kb a : Term) (n : Nat) (u : Term) :
    Star (app TO (app TN (bigF R (app (AlgR R) (NODEi R Ks Kb) a)) (num n)) u)
      (app (FamR R) a (app (AlgR R) (app TO (app TN Kb (num n)) u) a)) :=
  star_trans (star_app_l _ _ (star_app_l _ _ (star_app_r _ _ (beta3 _ _ _ _ _ _ _ _ _ _))))
    (star_trans (star_app_l _ _ (star_app_l _ _ (star_pi2 _ _ _ _ _ _)))
      (star_trans (star_app_l _ _ (star_Lam _ _ _ _ _ _)) (star_Lam _ _ _ _ _ _)))

/-- Rocq: `Analysis.HowardLowerCodes.rep_node`. -/
theorem rep_node (R : Ty) {Ks Kb : Term} {A : Type} {g : A → BOrd.{0}} {C : Type}
    {h : C → Ordinal.{0} → BOrd.{0}} (HKs : Typing [] Ks (KsT R)) (HKb : Typing [] Kb (KbT R))
    (Hs : ∀ x : A, ∃ n, rep R (app TN Ks (num n)) (g x))
    (Hb : ∀ c : C, ∃ n, ∀ u, Typing [] u TO → rep R (app TO (app TN Kb (num n)) u) (h c (term_height u))) :
    rep R (NODEi R Ks Kb) (BOrd.bnode A g C h) := by
  refine ⟨typing_NODEi HKs HKb, fun ρ a Hρ Ha Hr => ⟨fun x => ?_, fun c => ?_⟩⟩
  · obtain ⟨n, Hn⟩ := Hs x
    exact ⟨n, Hρ.1 _ _ _ (NODE_small R Ks Kb a n)
      (.app _ _ _ _ (typing_smallF (.app _ _ _ _ (typing_NODEi HKs HKb) Ha)) (typing_num [] n))
      (rep_fold Hn Hρ Ha Hr)⟩
  · obtain ⟨n, Hn⟩ := Hb c
    exact ⟨n, fun u Hu => Hρ.1 _ _ _ (NODE_big R Ks Kb a n u)
      (.app _ _ _ _ (.app _ _ _ _ (typing_bigF (.app _ _ _ _ (typing_NODEi HKs HKb) Ha)) (typing_num [] n)) Hu)
      (rep_fold (Hn u Hu) Hρ Ha Hr)⟩

/-! ### Union of two families -/

/-- Rocq: `Analysis.HowardLowerCodes.famU`. -/
def famU (R : Ty) (f1 f2 : Term) : Term :=
  tpair (TAr TN R) (TAr TN (TAr TO R)) (UNION2 R (smallF R f1) (smallF R f2))
    (UNION2 (TAr TO R) (bigF R f1) (bigF R f2))

/-- Rocq: `Analysis.HowardLowerCodes.wt_famU`. -/
theorem wt_famU {Γ : Nat → Ty} {R : Ty} {f1 f2 : Term} (H1 : Wt Γ f1 (FamR R)) (H2 : Wt Γ f2 (FamR R)) :
    Wt Γ (famU R f1 f2) (FamR R) :=
  wt_tpair (wt_UNION2 (wt_pi1 H1) (wt_pi1 H2)) (wt_UNION2 (wt_pi2 H1) (wt_pi2 H2))

/-- Rocq: `Analysis.HowardLowerCodes.typing_famU`. -/
theorem typing_famU {R : Ty} {f1 f2 : Term} (H1 : Typing [] f1 (FamR R)) (H2 : Typing [] f2 (FamR R)) :
    Typing [] (famU R f1 f2) (FamR R) :=
  .app _ _ _ _ (.app _ _ _ _ (.P _ _) (typing_UNION2 (typing_smallF H1) (typing_smallF H2)))
    (typing_UNION2 (typing_bigF H1) (typing_bigF H2))

/-- Rocq: `Analysis.HowardLowerCodes.fvb_famU`. -/
theorem fvb_famU {j : Nat} (R : Ty) {f1 f2 : Term} (H1 : fvb j f1) (H2 : fvb j f2) : fvb j (famU R f1 f2) :=
  ⟨⟨trivial, fvb_UNION2 R ⟨trivial, H1⟩ ⟨trivial, H2⟩⟩, fvb_UNION2 _ ⟨trivial, H1⟩ ⟨trivial, H2⟩⟩

/-- Rocq: `Analysis.HowardLowerCodes.tsub_famU`. -/
theorem tsub_famU (ρ : Nat → Term) (R : Ty) (f1 f2 : Term) :
    tsub ρ (famU R f1 f2) =
      tpair (TAr TN R) (TAr TN (TAr TO R))
        (app (TAr TN (TAr TN R)) (tsub ρ (UNION R))
          (app (TAr TN R) (app (TAr TN R) (tsub ρ (TWOF R)) (smallF R (tsub ρ f1))) (smallF R (tsub ρ f2))))
        (app (TAr TN (TAr TN (TAr TO R))) (tsub ρ (UNION (TAr TO R)))
          (app (TAr TN (TAr TO R)) (app (TAr TN (TAr TO R)) (tsub ρ (TWOF (TAr TO R))) (bigF R (tsub ρ f1)))
            (bigF R (tsub ρ f2)))) := rfl

/-- Substitution into `famU` leaves its closed constants alone. -/
theorem tsub_famU_c (ρ : Nat → Term) (R : Ty) (f1 f2 : Term) :
    tsub ρ (famU R f1 f2) = famU R (tsub ρ f1) (tsub ρ f2) := by
  rw [tsub_famU, typing_closed (typing_UNION R), typing_closed (typing_UNION (TAr TO R)),
    typing_closed (typing_TWOF R), typing_closed (typing_TWOF (TAr TO R))]
  rfl

/-- Rocq: `Analysis.HowardLowerCodes.covers_famU`. -/
theorem covers_famU {R : Ty} {ρ : Term → BOrd.{0} → Prop} {f1 f2 : Term} {x y : BOrd.{0}} (Hρ : good R ρ)
    (H1 : Typing [] f1 (FamR R)) (H2 : Typing [] f2 (FamR R)) (Hx : covers R ρ f1 x) (Hy : covers R ρ f2 y) :
    covers R ρ (famU R f1 f2) (blub x y) := by
  have HU := typing_famU H1 H2
  cases x with
  | bnode A g C h =>
    cases y with
    | bnode B g' D h' =>
      refine ⟨fun ab => ?_, fun cd => ?_⟩
      · match ab with
        | .inl a =>
          obtain ⟨n, Hn⟩ := Hx.1 a
          obtain ⟨m, Hm⟩ := UNION2_hit1 R n (typing_smallF H1) (typing_smallF H2)
          exact ⟨m, Hρ.1 _ _ _ (star_trans (star_app_l _ _ (star_pi1 _ _ _ _ _ _)) Hm)
            (.app _ _ _ _ (typing_smallF HU) (typing_num [] m)) Hn⟩
        | .inr b =>
          obtain ⟨n, Hn⟩ := Hy.1 b
          obtain ⟨m, Hm⟩ := UNION2_hit2 R n (typing_smallF H1) (typing_smallF H2)
          exact ⟨m, Hρ.1 _ _ _ (star_trans (star_app_l _ _ (star_pi1 _ _ _ _ _ _)) Hm)
            (.app _ _ _ _ (typing_smallF HU) (typing_num [] m)) Hn⟩
      · match cd with
        | .inl c =>
          obtain ⟨n, Hn⟩ := Hx.2 c
          obtain ⟨m, Hm⟩ := UNION2_hit1 (TAr TO R) n (typing_bigF H1) (typing_bigF H2)
          exact ⟨m, fun u Hu => Hρ.1 _ _ _
            (star_app_l _ _ (star_trans (star_app_l _ _ (star_pi2 _ _ _ _ _ _)) Hm))
            (.app _ _ _ _ (.app _ _ _ _ (typing_bigF HU) (typing_num [] m)) Hu) (Hn u Hu)⟩
        | .inr d =>
          obtain ⟨n, Hn⟩ := Hy.2 d
          obtain ⟨m, Hm⟩ := UNION2_hit2 (TAr TO R) n (typing_bigF H1) (typing_bigF H2)
          exact ⟨m, fun u Hu => Hρ.1 _ _ _
            (star_app_l _ _ (star_trans (star_app_l _ _ (star_pi2 _ _ _ _ _ _)) Hm))
            (.app _ _ _ _ (.app _ _ _ _ (typing_bigF HU) (typing_num [] m)) Hu) (Hn u Hu)⟩

/-! ### Joins -/

/-- Rocq: `Analysis.HowardLowerCodes.LUB`. -/
def LUB (R : Ty) : Term :=
  Lam (KC R) [] (Lam (KC R) [KC R] (Lam (AlgR R) [KC R, KC R]
    (famU R (app (AlgR R) (var 2) (var 0)) (app (AlgR R) (var 1) (var 0)))))

/-- Rocq: `Analysis.HowardLowerCodes.typing_LUB`. -/
theorem typing_LUB (R : Ty) : Typing [] (LUB R) (TAr (KC R) (TAr (KC R) (KC R))) :=
  have H1 := typing_UNION R
  have H2 := typing_UNION (TAr TO R)
  have H3 := typing_TWOF R
  have H4 := typing_TWOF (TAr TO R)
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_famU (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl))
    (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl)))))) (by unfold LUB famU UNION2; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.LUBi`. -/
def LUBi (R : Ty) (κ1 κ2 : Term) : Term := app (KC R) (app (KC R) (LUB R) κ1) κ2

/-- Rocq: `Analysis.HowardLowerCodes.typing_LUBi`. -/
theorem typing_LUBi {R : Ty} {κ1 κ2 : Term} (H1 : Typing [] κ1 (KC R)) (H2 : Typing [] κ2 (KC R)) :
    Typing [] (LUBi R κ1 κ2) (KC R) :=
  .app _ _ _ _ (.app _ _ _ _ (typing_LUB R) H1) H2

/-- Rocq: `Analysis.HowardLowerCodes.LUB_red`. -/
theorem LUB_red (R : Ty) (κ1 κ2 a : Term) :
    Star (app (AlgR R) (LUBi R κ1 κ2) a) (famU R (app (AlgR R) κ1 a) (app (AlgR R) κ2 a)) := by
  have h := beta3 (KC R) (KC R) (AlgR R) (famU R (app (AlgR R) (var 2) (var 0)) (app (AlgR R) (var 1) (var 0)))
    (KC R) (KC R) (AlgR R) κ1 κ2 a
  rw [tsub_famU_c] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCodes.rep_lub`. -/
theorem rep_lub (R : Ty) {κ1 κ2 : Term} {x y : BOrd.{0}} (H1 : rep R κ1 x) (H2 : rep R κ2 y) :
    rep R (LUBi R κ1 κ2) (blub x y) :=
  ⟨typing_LUBi H1.1 H2.1, fun ρ a Hρ Ha Hr =>
    covers_star Hρ (LUB_red R κ1 κ2 a) (.app _ _ _ _ (typing_LUBi H1.1 H2.1) Ha)
      (covers_famU Hρ (.app _ _ _ _ H1.1 Ha) (.app _ _ _ _ H2.1 Ha) (H1.2 ρ a Hρ Ha Hr) (H2.2 ρ a Hρ Ha Hr))⟩

/-! ### Suprema of countable families -/

/-- `Fa = λi. Kf i a`, as `S Kf (K a)`. Rocq: `Analysis.HowardLowerCodes.Fa`. -/
def Fa (R : Ty) (Kf a : Term) : Term :=
  app (TAr TN (AlgR R)) (app (KsT R) (Sc TN (AlgR R) (FamR R)) Kf) (Kt (AlgR R) TN a)

/-- Rocq: `Analysis.HowardLowerCodes.SUPK`. -/
def SUPK (R : Ty) : Term :=
  Lam (KsT R) [] (Lam (AlgR R) [KsT R]
    (tpair (TAr TN R) (TAr TN (TAr TO R))
      (app (TAr TN (TAr TN R)) (UNION R)
        (COMP TN (FamR R) (TAr TN R) (P1c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0))))
      (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R))
        (COMP TN (FamR R) (TAr TN (TAr TO R)) (P2c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0))))))

/-- Rocq: `Analysis.HowardLowerCodes.wt_Fa`. -/
theorem wt_Fa {Γ : Nat → Ty} {R : Ty} {Kf a : Term} (H1 : Wt Γ Kf (KsT R)) (H2 : Wt Γ a (AlgR R)) :
    Wt Γ (Fa R Kf a) (TAr TN (FamR R)) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) H1) (wt_Kt _ H2)

/-- Rocq: `Analysis.HowardLowerCodes.typing_SUPK`. -/
theorem typing_SUPK (R : Ty) : Typing [] (SUPK R) (TAr (KsT R) (KC R)) :=
  have H1 := typing_UNION R
  have H2 := typing_UNION (TAr TO R)
  typing_of_wt (wt_Lam (wt_Lam (wt_tpair
    (.app _ _ _ _ (typing_wt H1 _) (wt_COMP (.P1 _ _) (wt_Fa (wt_var' rfl) (wt_var' rfl))))
    (.app _ _ _ _ (typing_wt H2 _) (wt_COMP (.P2 _ _) (wt_Fa (wt_var' rfl) (wt_var' rfl)))))))
    (by unfold SUPK; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.SUPKi`. -/
def SUPKi (R : Ty) (Kf : Term) : Term := app (KsT R) (SUPK R) Kf

/-- Rocq: `Analysis.HowardLowerCodes.typing_SUPKi`. -/
theorem typing_SUPKi {R : Ty} {Kf : Term} (H : Typing [] Kf (KsT R)) : Typing [] (SUPKi R Kf) (KC R) :=
  .app _ _ _ _ (typing_SUPK R) H

/-- Rocq: `Analysis.HowardLowerCodes.Fa_red`. -/
theorem Fa_red (R : Ty) (Kf a : Term) (i : Nat) :
    Star (app TN (Fa R Kf a) (num i)) (app (AlgR R) (app TN Kf (num i)) a) :=
  .step _ _ _ (.S _ _ _ _ _ _ _ _ _) (star_app_r _ _ (star_one (.K _ _ _ _ _ _)))

/-- Rocq: `Analysis.HowardLowerCodes.rep_sup`. -/
theorem rep_sup (R : Ty) {I : Type} (F : I → BOrd.{0}) {Kf : Term} (HKf : Typing [] Kf (KsT R))
    (HF : ∀ i, ∃ n, rep R (app TN Kf (num n)) (F i)) : rep R (SUPKi R Kf) (bsup F) := by
  refine ⟨typing_SUPKi HKf, fun ρ a Hρ Ha Hr => ?_⟩
  let Fa' := Fa R Kf a
  have HFa : Typing [] Fa' (TAr TN (FamR R)) :=
    .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) HKf) (.app _ _ _ _ (.K _ _) Ha)
  let P1 := COMP TN (FamR R) (TAr TN R) (P1c (TAr TN R) (TAr TN (TAr TO R))) Fa'
  let P2 := COMP TN (FamR R) (TAr TN (TAr TO R)) (P2c (TAr TN R) (TAr TN (TAr TO R))) Fa'
  have Hred : Star (app (AlgR R) (SUPKi R Kf) a)
      (tpair (TAr TN R) (TAr TN (TAr TO R)) (app (TAr TN (TAr TN R)) (UNION R) P1)
        (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R)) P2)) := by
    have h := beta2 (KsT R) (AlgR R) (tpair (TAr TN R) (TAr TN (TAr TO R))
      (app (TAr TN (TAr TN R)) (UNION R)
        (COMP TN (FamR R) (TAr TN R) (P1c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0))))
      (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R))
        (COMP TN (FamR R) (TAr TN (TAr TO R)) (P2c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0)))))
      (KsT R) (AlgR R) Kf a
    have e : tsub (ins 0 a (ins 0 Kf var)) (tpair (TAr TN R) (TAr TN (TAr TO R))
        (app (TAr TN (TAr TN R)) (UNION R)
          (COMP TN (FamR R) (TAr TN R) (P1c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0))))
        (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R))
          (COMP TN (FamR R) (TAr TN (TAr TO R)) (P2c (TAr TN R) (TAr TN (TAr TO R))) (Fa R (var 1) (var 0))))) =
        tpair (TAr TN R) (TAr TN (TAr TO R)) (app (TAr TN (TAr TN R)) (UNION R) P1)
          (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R)) P2) := by
      show tpair _ _ (app _ (tsub _ (UNION R)) _) (app _ (tsub _ (UNION (TAr TO R))) _) = _
      rw [typing_closed (typing_UNION R), typing_closed (typing_UNION (TAr TO R))]; rfl
    rw [e] at h
    exact h
  have HP1 : Typing [] P1 (TAr TN (TAr TN R)) := typing_COMP (.P1 _ _) HFa
  have HP2 : Typing [] P2 (TAr TN (TAr TN (TAr TO R))) := typing_COMP (.P2 _ _) HFa
  have Htp : Typing [] (tpair (TAr TN R) (TAr TN (TAr TO R)) (app (TAr TN (TAr TN R)) (UNION R) P1)
      (app (TAr TN (TAr TN (TAr TO R))) (UNION (TAr TO R)) P2)) (FamR R) :=
    .app _ _ _ _ (.app _ _ _ _ (.P _ _) (.app _ _ _ _ (typing_UNION R) HP1)) (.app _ _ _ _ (typing_UNION _) HP2)
  refine covers_star Hρ Hred (.app _ _ _ _ (typing_SUPKi HKf) Ha) ⟨fun ix => ?_, fun ic => ?_⟩
  · obtain ⟨i, x⟩ := ix
    obtain ⟨k, Hk⟩ := HF i
    obtain ⟨j, Hj⟩ := (Hk.2 ρ a Hρ Ha Hr).1 x
    obtain ⟨m, Hm'⟩ := UNION_hit R k j HP1
    refine ⟨m, Hρ.1 _ _ _ ?_ (.app _ _ _ _ (typing_pi1 Htp) (typing_num [] m)) Hj⟩
    refine star_trans (star_app_l _ _ (star_pi1 _ _ _ _ _ _)) (star_trans Hm' ?_)
    exact star_app_l _ _ (star_trans (COMP_red _ _ _ _ _ _ _) (star_app_r _ _ (Fa_red R Kf a k)))
  · obtain ⟨i, c⟩ := ic
    obtain ⟨k, Hk⟩ := HF i
    obtain ⟨j, Hj⟩ := (Hk.2 ρ a Hρ Ha Hr).2 c
    obtain ⟨m, Hm'⟩ := UNION_hit (TAr TO R) k j HP2
    refine ⟨m, fun u Hu => Hρ.1 _ _ _ ?_
      (.app _ _ _ _ (.app _ _ _ _ (typing_pi2 Htp) (typing_num [] m)) Hu) (Hj u Hu)⟩
    refine star_app_l _ _ (star_trans (star_app_l _ _ (star_pi2 _ _ _ _ _ _)) (star_trans Hm' ?_))
    exact star_app_l _ _ (star_trans (COMP_red _ _ _ _ _ _ _) (star_app_r _ _ (Fa_red R Kf a k)))

/-! ### Successor -/

/-- Rocq: `Analysis.HowardLowerCodes.SUCCi`. -/
def SUCCi (R : Ty) (κ : Term) : Term := NODEi R (Kt (KC R) TN κ) (inh (KbT R))

/-- Rocq: `Analysis.HowardLowerCodes.rep_succ`. -/
theorem rep_succ (R : Ty) {κ : Term} {x : BOrd.{0}} (Hx : rep R κ x) : rep R (SUCCi R κ) (bsucc x) :=
  rep_node R (.app _ _ _ _ (.K _ _) Hx.1) (typing_inh _)
    (fun _ => ⟨0, rep_star (star_one (.K _ _ _ _ _ _)) (.app _ _ _ _ (.app _ _ _ _ (.K _ _) Hx.1) (typing_num [] 0)) Hx⟩)
    (fun c => PEmpty.elim c)

/-! ### Addition -/

/-- The algebra `a_M fam = a (κ_M a ∪ fam)`. Rocq: `Analysis.HowardLowerCodes.AM`. -/
def AM (R : Ty) : Term :=
  Lam (FamR R) [AlgR R, KC R, KC R] (app (FamR R) (var 1) (famU R (app (AlgR R) (var 3) (var 1)) (var 0)))

/-- Rocq: `Analysis.HowardLowerCodes.ADD`. -/
def ADD (R : Ty) : Term :=
  Lam (KC R) [] (Lam (KC R) [KC R] (Lam (AlgR R) [KC R, KC R]
    (famU R (app (AlgR R) (var 2) (var 0)) (app (AlgR R) (var 1) (AM R)))))

/-- Rocq: `Analysis.HowardLowerCodes.wt_AM`. -/
theorem wt_AM (R : Ty) : Wt (ctx [AlgR R, KC R, KC R]) (AM R) (AlgR R) :=
  wt_Lam (.app _ _ _ _ (wt_var' rfl) (wt_famU (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl)) (wt_var' rfl)))

/-- Rocq: `Analysis.HowardLowerCodes.typing_ADD`. -/
theorem typing_ADD (R : Ty) : Typing [] (ADD R) (TAr (KC R) (TAr (KC R) (KC R))) :=
  have H1 := typing_UNION R
  have H2 := typing_UNION (TAr TO R)
  have H3 := typing_TWOF R
  have H4 := typing_TWOF (TAr TO R)
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_famU (.app _ _ _ _ (wt_var' rfl) (wt_var' rfl))
    (.app _ _ _ _ (wt_var' rfl) (wt_AM R))))))
    (by unfold ADD AM famU UNION2; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.ADDi`. -/
def ADDi (R : Ty) (κM κP : Term) : Term := app (KC R) (app (KC R) (ADD R) κM) κP

/-- Rocq: `Analysis.HowardLowerCodes.typing_ADDi`. -/
theorem typing_ADDi {R : Ty} {κM κP : Term} (H1 : Typing [] κM (KC R)) (H2 : Typing [] κP (KC R)) :
    Typing [] (ADDi R κM κP) (KC R) :=
  .app _ _ _ _ (.app _ _ _ _ (typing_ADD R) H1) H2

/-- Rocq: `Analysis.HowardLowerCodes.AMi`. -/
def AMi (R : Ty) (κM κP a : Term) : Term := tsub (ins 0 a (ins 0 κP (ins 0 κM var))) (AM R)

/-- Rocq: `Analysis.HowardLowerCodes.typing_AMi`. -/
theorem typing_AMi {R : Ty} {κM κP a : Term} (H1 : Typing [] κM (KC R)) (H2 : Typing [] κP (KC R))
    (H3 : Typing [] a (AlgR R)) : Typing [] (AMi R κM κP a) (AlgR R) := by
  have := typing_UNION R
  have := typing_UNION (TAr TO R)
  have := typing_TWOF R
  have := typing_TWOF (TAr TO R)
  refine typing_inst [AlgR R, KC R, KC R] (wt_AM R) (by show fvb 3 (AM R); unfold AM famU UNION2; fvb_tac) ?_
  intro i hi
  rcases lt_three_cases hi with rfl | rfl | rfl
  · exact H3
  · exact H2
  · exact H1

/-- Rocq: `Analysis.HowardLowerCodes.ADD_red`. -/
theorem ADD_red (R : Ty) (κM κP a : Term) :
    Star (app (AlgR R) (ADDi R κM κP) a) (famU R (app (AlgR R) κM a) (app (AlgR R) κP (AMi R κM κP a))) := by
  have h := beta3 (KC R) (KC R) (AlgR R) (famU R (app (AlgR R) (var 2) (var 0)) (app (AlgR R) (var 1) (AM R)))
    (KC R) (KC R) (AlgR R) κM κP a
  rw [tsub_famU_c] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCodes.AM_red`. -/
theorem AM_red (R : Ty) (κM κP a fam : Term) :
    Star (app (FamR R) (AMi R κM κP a) fam) (app (FamR R) a (famU R (app (AlgR R) κM a) fam)) := by
  have h := star_Lam (FamR R) [AlgR R, KC R, KC R]
    (app (FamR R) (var 1) (famU R (app (AlgR R) (var 3) (var 1)) (var 0)))
    (ins 0 a (ins 0 κP (ins 0 κM var))) (FamR R) fam
  have e : tsub (ins 0 fam (ins 0 a (ins 0 κP (ins 0 κM var))))
      (app (FamR R) (var 1) (famU R (app (AlgR R) (var 3) (var 1)) (var 0))) =
      app (FamR R) a (famU R (app (AlgR R) κM a) fam) := by
    show app _ _ (tsub _ (famU R _ _)) = _
    rw [tsub_famU_c]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCodes.rep_add`. -/
theorem rep_add (R : Ty) {κM κP : Term} {M P : BOrd.{0}} (HM : rep R κM M) (HP : rep R κP P) :
    rep R (ADDi R κM κP) (badd M P) := by
  refine ⟨typing_ADDi HM.1 HP.1, fun ρ a Hρ Ha Hr => ?_⟩
  have HAM : Typing [] (AMi R κM κP a) (AlgR R) := typing_AMi HM.1 HP.1 Ha
  have HcM : covers R ρ (app (AlgR R) κM a) M := HM.2 ρ a Hρ Ha Hr
  have HfM : Typing [] (app (AlgR R) κM a) (FamR R) := .app _ _ _ _ HM.1 Ha
  refine covers_star Hρ (ADD_red R κM κP a) (.app _ _ _ _ (typing_ADDi HM.1 HP.1) Ha) ?_
  -- the children of `P`, shifted by `M`
  let ρM := fun r T => ρ r (badd M T)
  have HρM : good R ρM :=
    ⟨fun N N' T Hs HT HN => Hρ.1 _ _ _ Hs HT HN,
     fun r T T' HT HN => Hρ.2 _ _ _ (bsub_badd_r M _ _ HT) HN⟩
  have HrM : respects R ρM (AMi R κM κP a) := by
    intro fam T Hfam HcT
    refine Hρ.1 _ _ _ (AM_red R κM κP a fam) (.app _ _ _ _ HAM Hfam) ?_
    refine Hr _ _ (typing_famU HfM Hfam) ?_
    cases T with
    | bnode B g D h => exact covers_famU Hρ HfM Hfam HcM HcT
  have HcP := HP.2 ρM (AMi R κM κP a) HρM HAM HrM
  cases P with
  | bnode B g D h => exact covers_famU Hρ HfM (.app _ _ _ _ HP.1 HAM) HcM HcP

/-! ### `embed (height t)`, by recursion on `t` -/

/-- Rocq: `Analysis.HowardLowerCodes.STEPEMB`. -/
def STEPEMB (R : Ty) : Term := Lam (TAr TN TO) [] (Lam (KsT R) [TAr TN TO] (NODEi R (var 0) (inh (KbT R))))

/-- Rocq: `Analysis.HowardLowerCodes.typing_STEPEMB`. -/
theorem typing_STEPEMB (R : Ty) : Typing [] (STEPEMB R) (GO (KC R)) :=
  have H1 := typing_NODE R
  have H2 := typing_inh (KbT R)
  typing_of_wt (wt_Lam (wt_Lam (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _) (wt_var' rfl)) (typing_wt H2 _))))
    (by unfold STEPEMB NODEi; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.EMBi`. -/
def EMBi (R : Ty) (t : Term) : Term := roapp (KC R) t (KZERO R) (STEPEMB R)

/-- Rocq: `Analysis.HowardLowerCodes.typing_EMBi`. -/
theorem typing_EMBi (R : Ty) {t : Term} (Ht : Typing [] t TO) : Typing [] (EMBi R t) (KC R) :=
  typing_roapp Ht (typing_KZERO R) (typing_STEPEMB R)

/-- Rocq: `Analysis.HowardLowerCodes.ord_le_of_eq`. -/
theorem ord_le_of_eq {x y : Ordinal.{0}} (H : x ≈ y) : x ≤ y := H.le

/-- Rocq: `Analysis.HowardLowerCodes.rep_emb`. -/
theorem rep_emb (R : Ty) : ∀ t, Typing [] t TO → rep R (EMBi R t) (embed (term_height t)) := by
  refine O_ind _ ?_ ?_ ?_
  · intro t t' Hs Ht IH
    rw [← term_height_star Hs Ht]
    exact rep_star (roapp_star _ _ _ Hs) (typing_EMBi R Ht) IH
  · rw [term_height_ZO]
    exact rep_star (roapp_ZO _ _ _) (typing_EMBi R .ZO) (rep_empty R (fun e => PEmpty.elim e) (fun e => PEmpty.elim e))
  · intro G HG IH
    let r := rfapp (KC R) G (KZERO R) (STEPEMB R)
    have Hr : Typing [] r (KsT R) := typing_rfapp HG (typing_KZERO R) (typing_STEPEMB R)
    refine rep_bsub (T := embed (Ordinal.mk Nat fun n => term_height (app TN G (num n)))) ?_
      (bsub_embed _ _ (ord_le_of_eq (term_height_Sup _ HG)))
    have Hred : Star (EMBi R (SupT G)) (NODEi R r (inh (KbT R))) := by
      have h := beta2 (TAr TN TO) (KsT R) (NODEi R (var 0) (inh (KbT R))) (TAr TN TO) (KsT R) G r
      have e : tsub (ins 0 r (ins 0 G var)) (NODEi R (var 0) (inh (KbT R))) = NODEi R r (inh (KbT R)) := by
        show app _ (app _ (tsub _ (NODE R)) _) (tsub _ (inh (KbT R))) = _
        rw [typing_closed (typing_NODE R), typing_closed (typing_inh (KbT R))]; rfl
      rw [e] at h
      exact star_trans (roapp_Sup _ _ _ _) h
    refine rep_star Hred (typing_EMBi R (typing_SupT HG)) (rep_node R Hr (typing_inh _) (fun n => ⟨n, ?_⟩)
      (fun c => PEmpty.elim c))
    exact rep_star (rfapp_num _ _ _ _ n) (.app _ _ _ _ Hr (typing_num [] n)) (IH n)

/-- Rocq: `Analysis.HowardLowerCodes.EMBF`. -/
def EMBF (R : Ty) : Term := Lam TO [] (EMBi R (var 0))

/-- Rocq: `Analysis.HowardLowerCodes.typing_EMBF`. -/
theorem typing_EMBF (R : Ty) : Typing [] (EMBF R) (TAr TO (KC R)) :=
  have H1 := typing_KZERO R
  have H2 := typing_STEPEMB R
  typing_of_wt (wt_Lam (wt_roapp (wt_var' rfl) (typing_wt H1 _) (typing_wt H2 _)))
    (by unfold EMBF EMBi; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.EMBF_red`. -/
theorem EMBF_red (R : Ty) (t : Term) : Star (app TO (EMBF R) t) (EMBi R t) := by
  have h := beta TO [] (EMBi R (var 0)) TO t
  have e : tsub (ins 0 t var) (EMBi R (var 0)) = EMBi R t := by
    show roapp _ _ (tsub _ (KZERO R)) (tsub _ (STEPEMB R)) = _
    rw [typing_closed (typing_KZERO R), typing_closed (typing_STEPEMB R)]; rfl
  rw [e] at h
  exact h

/-! ### Ω -/

/-- Rocq: `Analysis.HowardLowerCodes.OMEGAK`. -/
def OMEGAK (R : Ty) : Term := NODEi R (inh (KsT R)) (Kt (TAr TO (KC R)) TN (EMBF R))

/-- Rocq: `Analysis.HowardLowerCodes.typing_OMEGAK`. -/
theorem typing_OMEGAK (R : Ty) : Typing [] (OMEGAK R) (KC R) :=
  typing_NODEi (typing_inh _) (.app _ _ _ _ (.K _ _) (typing_EMBF R))

/-- Rocq: `Analysis.HowardLowerCodes.rep_Omega`. -/
theorem rep_Omega (R : Ty) : rep R (OMEGAK R) bOmega :=
  rep_node R (typing_inh _) (.app _ _ _ _ (.K _ _) (typing_EMBF R)) (fun e => PEmpty.elim e)
    (fun _ => ⟨0, fun u Hu => rep_star (star_trans (star_app_l _ _ (star_one (.K _ _ _ _ _ _))) (EMBF_red R u))
      (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.K _ _) (typing_EMBF R)) (typing_num [] 0)) Hu)
      (rep_emb R u Hu)⟩)

/-! ### `bmul P (embed (height t))`, by recursion on `t` -/

/-- `λx. ADD x κP`, as `S ADD (K κP)`. Rocq: `Analysis.HowardLowerCodes.ADDR`. -/
def ADDR (R : Ty) (κP : Term) : Term :=
  app (TAr (KC R) (KC R)) (app (TAr (KC R) (TAr (KC R) (KC R))) (Sc (KC R) (KC R) (KC R)) (ADD R))
    (Kt (KC R) (KC R) κP)

/-- Rocq: `Analysis.HowardLowerCodes.wt_ADDR`. -/
theorem wt_ADDR {Γ : Nat → Ty} {R : Ty} {κP : Term} (H : Wt Γ κP (KC R)) : Wt Γ (ADDR R κP) (TAr (KC R) (KC R)) :=
  .app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (typing_wt (typing_ADD R) _)) (wt_Kt _ H)

/-- Rocq: `Analysis.HowardLowerCodes.ADDR_red`. -/
theorem ADDR_red (R : Ty) (κP x : Term) : Star (app (KC R) (ADDR R κP) x) (ADDi R x κP) :=
  .step _ _ _ (.S _ _ _ _ _ _ _ _ _) (star_app_r _ _ (star_one (.K _ _ _ _ _ _)))

/-- Rocq: `Analysis.HowardLowerCodes.STEPMF`. -/
def STEPMF (R : Ty) : Term :=
  Lam (KC R) [] (Lam (TAr TN TO) [KC R] (Lam (KsT R) [TAr TN TO, KC R]
    (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (ADDR R (var 2)) (var 0))) (KZERO R))))

/-- Rocq: `Analysis.HowardLowerCodes.typing_STEPMF`. -/
theorem typing_STEPMF (R : Ty) : Typing [] (STEPMF R) (TAr (KC R) (GO (KC R))) :=
  have H1 := typing_LUB R
  have H2 := typing_SUPK R
  have H3 := typing_KZERO R
  have H4 := typing_ADD R
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _)
    (.app _ _ _ _ (typing_wt H2 _) (wt_COMP (wt_ADDR (wt_var' rfl)) (wt_var' rfl)))) (typing_wt H3 _)))))
    (by unfold STEPMF LUBi SUPKi COMP ADDR; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.MULE`. -/
def MULE (R : Ty) : Term :=
  Lam (KC R) [] (Lam TO [KC R] (roapp (KC R) (var 0) (KZERO R) (app (KC R) (STEPMF R) (var 1))))

/-- Rocq: `Analysis.HowardLowerCodes.typing_MULE`. -/
theorem typing_MULE (R : Ty) : Typing [] (MULE R) (TAr (KC R) (TAr TO (KC R))) :=
  have H1 := typing_KZERO R
  have H2 := typing_STEPMF R
  typing_of_wt (wt_Lam (wt_Lam (wt_roapp (wt_var' rfl) (typing_wt H1 _)
    (.app _ _ _ _ (typing_wt H2 _) (wt_var' rfl))))) (by unfold MULE; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.MULEi`. -/
def MULEi (R : Ty) (κP t : Term) : Term := app TO (app (KC R) (MULE R) κP) t

/-- Rocq: `Analysis.HowardLowerCodes.MULE_red`. -/
theorem MULE_red (R : Ty) (κP t : Term) :
    Star (MULEi R κP t) (roapp (KC R) t (KZERO R) (app (KC R) (STEPMF R) κP)) := by
  have h := beta2 (KC R) TO (roapp (KC R) (var 0) (KZERO R) (app (KC R) (STEPMF R) (var 1))) (KC R) TO κP t
  have e : tsub (ins 0 t (ins 0 κP var)) (roapp (KC R) (var 0) (KZERO R) (app (KC R) (STEPMF R) (var 1))) =
      roapp (KC R) t (KZERO R) (app (KC R) (STEPMF R) κP) := by
    show roapp _ _ (tsub _ (KZERO R)) (app _ (tsub _ (STEPMF R)) _) = _
    rw [typing_closed (typing_KZERO R), typing_closed (typing_STEPMF R)]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCodes.rep_mule`. -/
theorem rep_mule (R : Ty) {κP : Term} {P : BOrd.{0}} (HP : rep R κP P) :
    ∀ t, Typing [] t TO → rep R (MULEi R κP t) (bmul P (embed (term_height t))) := by
  have HκP := HP.1
  let STEP := app (KC R) (STEPMF R) κP
  have HSTEP : Typing [] STEP (GO (KC R)) := .app _ _ _ _ (typing_STEPMF R) HκP
  have key : ∀ t, Typing [] t TO → rep R (roapp (KC R) t (KZERO R) STEP) (bmul P (embed (term_height t))) := by
    refine O_ind _ ?_ ?_ ?_
    · intro t t' Hs Ht IH
      rw [← term_height_star Hs Ht]
      exact rep_star (roapp_star _ _ _ Hs) (typing_roapp Ht (typing_KZERO R) HSTEP) IH
    · rw [term_height_ZO]
      exact rep_star (roapp_ZO _ _ _) (typing_roapp .ZO (typing_KZERO R) HSTEP)
        (rep_empty R (fun x => match x with
          | .inl ⟨b, _⟩ => PEmpty.elim b
          | .inr e => PEmpty.elim e)
          (fun x => match x with
          | .inl ⟨b, _⟩ => PEmpty.elim b
          | .inr e => PEmpty.elim e))
    · intro G HG IH
      let r := rfapp (KC R) G (KZERO R) STEP
      have Hr : Typing [] r (KsT R) := typing_rfapp HG (typing_KZERO R) HSTEP
      let h := fun n => term_height (app TN G (num n))
      refine rep_bsub (T := bmul P (embed (Ordinal.mk Nat h))) ?_
        (bsub_bmul_r _ _ _ (bsub_embed _ _ (ord_le_of_eq (term_height_Sup _ HG))))
      let Fam := COMP TN (KC R) (KC R) (ADDR R κP) r
      have HFam : Typing [] Fam (KsT R) :=
        typing_COMP (.app _ _ _ _ (.app _ _ _ _ (.S _ _ _) (typing_ADD R)) (.app _ _ _ _ (.K _ _) HκP)) Hr
      have Hred : Star (roapp (KC R) (SupT G) (KZERO R) STEP) (LUBi R (SUPKi R Fam) (KZERO R)) := by
        have h1 := beta3 (KC R) (TAr TN TO) (KsT R)
          (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (ADDR R (var 2)) (var 0))) (KZERO R))
          (KC R) (TAr TN TO) (KsT R) κP G r
        have e : tsub (ins 0 r (ins 0 G (ins 0 κP var)))
            (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (ADDR R (var 2)) (var 0))) (KZERO R)) =
            LUBi R (SUPKi R Fam) (KZERO R) := by
          show app _ (app _ (tsub _ (LUB R)) (app _ (tsub _ (SUPK R))
            (COMP _ _ _ (app _ (app _ _ (tsub _ (ADD R))) _) _))) (tsub _ (KZERO R)) = _
          rw [typing_closed (typing_LUB R), typing_closed (typing_SUPK R), typing_closed (typing_ADD R),
            typing_closed (typing_KZERO R)]; rfl
        rw [e] at h1
        exact star_trans (roapp_Sup _ _ _ _) h1
      refine rep_star Hred (typing_roapp (typing_SupT HG) (typing_KZERO R) HSTEP) ?_
      refine rep_lub R (rep_sup R _ HFam (fun n => ⟨n, ?_⟩))
        (rep_empty R (fun e => PEmpty.elim e) (fun e => PEmpty.elim e))
      have Hrn : Typing [] (app TN r (num n)) (KC R) := .app _ _ _ _ Hr (typing_num [] n)
      exact rep_star (star_trans (COMP_red _ _ _ _ _ _ _) (ADDR_red R κP _)) (.app _ _ _ _ HFam (typing_num [] n))
        (rep_add R (rep_star (rfapp_num _ _ _ _ n) Hrn (IH n)) HP)
  intro t Ht
  exact rep_star (MULE_red R κP t) (.app _ _ _ _ (.app _ _ _ _ (typing_MULE R) HκP) Ht) (key t Ht)

/-! ### `bmul P Ω` -/

/-- Rocq: `Analysis.HowardLowerCodes.MULOi`. -/
def MULOi (R : Ty) (κP : Term) : Term :=
  LUBi R (SUPKi R (inh (KsT R))) (NODEi R (inh (KsT R)) (Kt (TAr TO (KC R)) TN (app (KC R) (MULE R) κP)))

/-- Rocq: `Analysis.HowardLowerCodes.wt_MULOi`. -/
theorem wt_MULOi {Γ : Nat → Ty} {R : Ty} {κP : Term} (H : Wt Γ κP (KC R)) : Wt Γ (MULOi R κP) (KC R) :=
  .app _ _ _ _ (.app _ _ _ _ (typing_wt (typing_LUB R) _)
    (.app _ _ _ _ (typing_wt (typing_SUPK R) _) (typing_wt (typing_inh _) _)))
    (.app _ _ _ _ (.app _ _ _ _ (typing_wt (typing_NODE R) _) (typing_wt (typing_inh _) _))
      (wt_Kt _ (.app _ _ _ _ (typing_wt (typing_MULE R) _) H)))

/-- Rocq: `Analysis.HowardLowerCodes.rep_mulO`. -/
theorem rep_mulO (R : Ty) {κP : Term} {P : BOrd.{0}} (HP : rep R κP P) : rep R (MULOi R κP) (bmul P bOmega) := by
  have HκP := HP.1
  refine rep_lub R (rep_sup R _ (typing_inh _) (fun i => PEmpty.elim i)) ?_
  refine rep_node R (typing_inh _) (.app _ _ _ _ (.K _ _) (.app _ _ _ _ (typing_MULE R) HκP))
    (fun e => PEmpty.elim e) (fun _ => ⟨0, fun u Hu => ?_⟩)
  exact rep_star (star_app_l _ _ (star_one (.K _ _ _ _ _ _)))
    (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (.K _ _) (.app _ _ _ _ (typing_MULE R) HκP)) (typing_num [] 0)) Hu)
    (rep_mule R HP u Hu)

/-! ## The exponential `bexpΩ`, one type level up -/

/-- Rocq: `Analysis.HowardLowerCodes.MULOF`. -/
def MULOF (R : Ty) : Term := Lam (KC R) [] (MULOi R (var 0))

/-- Rocq: `Analysis.HowardLowerCodes.typing_MULOF`. -/
theorem typing_MULOF (R : Ty) : Typing [] (MULOF R) (TAr (KC R) (KC R)) :=
  have H1 := typing_LUB R
  have H2 := typing_SUPK R
  have H3 := typing_NODE R
  have H4 := typing_MULE R
  have H5 := typing_inh (KsT R)
  typing_of_wt (wt_Lam (wt_MULOi (wt_var' rfl))) (by unfold MULOF MULOi LUBi SUPKi NODEi; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.MULOF_red`. -/
theorem MULOF_red (R : Ty) (κ : Term) : Star (app (KC R) (MULOF R) κ) (MULOi R κ) := by
  have h := beta (KC R) [] (MULOi R (var 0)) (KC R) κ
  have e : tsub (ins 0 κ var) (MULOi R (var 0)) = MULOi R κ := by
    show app _ (app _ (tsub _ (LUB R)) (app _ (tsub _ (SUPK R)) (tsub _ (inh (KsT R)))))
      (app _ (app _ (tsub _ (NODE R)) (tsub _ (inh (KsT R)))) (app _ _ (app _ (tsub _ (MULE R)) _))) = _
    rw [typing_closed (typing_LUB R), typing_closed (typing_SUPK R), typing_closed (typing_NODE R),
      typing_closed (typing_MULE R), typing_closed (typing_inh (KsT R))]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCodes.EXPALG`. -/
def EXPALG (R : Ty) : Term :=
  Lam (FamR (KC R)) []
    (LUBi R (SUCCi R (KZERO R))
      (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (MULOF R) (smallF (KC R) (var 0))))
        (NODEi R (inh (KsT R)) (bigF (KC R) (var 0)))))

/-- Rocq: `Analysis.HowardLowerCodes.typing_EXPALG`. -/
theorem typing_EXPALG (R : Ty) : Typing [] (EXPALG R) (AlgR (KC R)) :=
  have H1 := typing_LUB R
  have H2 := typing_SUPK R
  have H3 := typing_NODE R
  have H4 := typing_KZERO R
  have H5 := typing_MULOF R
  have H6 := typing_inh (KsT R)
  have H7 := typing_inh (KbT R)
  typing_of_wt (wt_Lam (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _)
    (.app _ _ _ _ (.app _ _ _ _ (typing_wt H3 _) (wt_Kt _ (typing_wt H4 _))) (typing_wt H7 _)))
    (.app _ _ _ _ (.app _ _ _ _ (typing_wt H1 _)
      (.app _ _ _ _ (typing_wt H2 _) (wt_COMP (typing_wt H5 _) (wt_pi1 (wt_var' rfl)))))
      (.app _ _ _ _ (.app _ _ _ _ (typing_wt H3 _) (typing_wt H6 _)) (wt_pi2 (wt_var' rfl))))))
    (by unfold EXPALG LUBi SUCCi SUPKi NODEi COMP smallF bigF; fvb_tac)

/-- Rocq: `Analysis.HowardLowerCodes.EXPALG_red`. -/
theorem EXPALG_red (R : Ty) (fam : Term) :
    Star (app (FamR (KC R)) (EXPALG R) fam)
      (LUBi R (SUCCi R (KZERO R))
        (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (MULOF R) (smallF (KC R) fam)))
          (NODEi R (inh (KsT R)) (bigF (KC R) fam)))) := by
  have h := beta (FamR (KC R)) [] (LUBi R (SUCCi R (KZERO R))
      (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (MULOF R) (smallF (KC R) (var 0))))
        (NODEi R (inh (KsT R)) (bigF (KC R) (var 0))))) (FamR (KC R)) fam
  have e : tsub (ins 0 fam var) (LUBi R (SUCCi R (KZERO R))
      (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (MULOF R) (smallF (KC R) (var 0))))
        (NODEi R (inh (KsT R)) (bigF (KC R) (var 0))))) =
      LUBi R (SUCCi R (KZERO R))
        (LUBi R (SUPKi R (COMP TN (KC R) (KC R) (MULOF R) (smallF (KC R) fam)))
          (NODEi R (inh (KsT R)) (bigF (KC R) fam))) := by
    show app _ (app _ (tsub _ (LUB R))
        (app _ (app _ (tsub _ (NODE R)) (app _ _ (tsub _ (KZERO R)))) (tsub _ (inh (KbT R)))))
      (app _ (app _ (tsub _ (LUB R)) (app _ (tsub _ (SUPK R)) (COMP _ _ _ (tsub _ (MULOF R)) _)))
        (app _ (app _ (tsub _ (NODE R)) (tsub _ (inh (KsT R)))) _)) = _
    rw [typing_closed (typing_LUB R), typing_closed (typing_NODE R), typing_closed (typing_KZERO R),
      typing_closed (typing_inh (KbT R)), typing_closed (typing_SUPK R), typing_closed (typing_MULOF R),
      typing_closed (typing_inh (KsT R))]; rfl
  rw [e] at h
  exact h

/-- Rocq: `Analysis.HowardLowerCodes.ρexp`. -/
def ρexp (R : Ty) (κ : Term) (T : BOrd.{0}) : Prop := rep R κ (bexpΩ T)

/-- Rocq: `Analysis.HowardLowerCodes.good_ρexp`. -/
theorem good_ρexp (R : Ty) : good (KC R) (ρexp R) :=
  ⟨fun _ _ _ Hs HM H => rep_star Hs HM H, fun _ _ _ HT H => rep_bsub H (bsub_bexpΩ _ _ HT)⟩

/-- Rocq: `Analysis.HowardLowerCodes.respects_EXPALG`. -/
theorem respects_EXPALG (R : Ty) : respects (KC R) (ρexp R) (EXPALG R) := by
  intro fam T Hfam HcT
  have HS : Typing [] (smallF (KC R) fam) (KsT R) := typing_smallF Hfam
  have HB : Typing [] (bigF (KC R) fam) (KbT R) := typing_bigF Hfam
  have HC := typing_COMP (typing_MULOF R) HS
  refine rep_star (EXPALG_red R fam) (.app _ _ _ _ (typing_EXPALG R) Hfam) ?_
  cases T with
  | bnode B g D h =>
    refine rep_lub R (rep_succ R (rep_empty R (fun e => PEmpty.elim e) (fun e => PEmpty.elim e))) ?_
    refine rep_lub R (rep_sup R _ HC (fun b => ?_)) (rep_node R (typing_inh _) HB
      (fun e => PEmpty.elim e) (fun d => HcT.2 d))
    obtain ⟨n, Hn⟩ := HcT.1 b
    exact ⟨n, rep_star (star_trans (COMP_red _ _ _ _ _ _ _) (MULOF_red R _)) (.app _ _ _ _ HC (typing_num [] n))
      (rep_mulO R Hn)⟩

/-- Rocq: `Analysis.HowardLowerCodes.EXPi`. -/
def EXPi (R : Ty) (κ' : Term) : Term := app (FamR (KC R)) (EXPALG R) (app (AlgR (KC R)) κ' (EXPALG R))

/-- Rocq: `Analysis.HowardLowerCodes.rep_exp`. -/
theorem rep_exp (R : Ty) {κ' : Term} {y : BOrd.{0}} (H : rep (KC R) κ' y) : rep R (EXPi R κ') (bexpΩ y) :=
  rep_fold (ρ := ρexp R) H (good_ρexp R) (typing_EXPALG R) (respects_EXPALG R)

/-! ## The tower

`btower m` at level `k` comes from `btower 0 = Ω + 1` at level `k + m` by `m`
exponentials, each lowering the level by one. -/

/-- Rocq: `Analysis.HowardLowerCodes.lvl`. -/
def lvl : Nat → Ty
  | 0 => TAr TO TO
  | k + 1 => KC (lvl k)

/-- Rocq: `Analysis.HowardLowerCodes.tcode`. -/
def tcode : Nat → Nat → Term
  | 0, k => SUCCi (lvl k) (OMEGAK (lvl k))
  | m + 1, k => EXPi (lvl k) (tcode m (k + 1))

/-- Rocq: `Analysis.HowardLowerCodes.rep_tcode`. -/
theorem rep_tcode : ∀ m k, rep (lvl k) (tcode m k) (btower m)
  | 0, _ => rep_succ _ (rep_Omega _)
  | m + 1, k => rep_exp _ (rep_tcode m (k + 1))

end ConstructiveOrdinals.HowardLower
