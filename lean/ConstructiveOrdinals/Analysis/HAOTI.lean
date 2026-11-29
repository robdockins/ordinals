import ConstructiveOrdinals.Analysis.HowardLowerCFE
import ConstructiveOrdinals.Analysis.HowardLowerFam
import ConstructiveOrdinals.Analysis.HAOBound
import ConstructiveOrdinals.Analysis.HAODerived

/-!
# Provable accessibility in HAO is bounded by the Bachmann–Howard ordinal

Port of `Ordinal/Analysis/HAOTI.v`.

Howard's Theorem 4.2 ("A system of abstract constructive ordinals", JSL 37,
1972), in constructive form. A decidable relation `≺` on the numbers is a closed
term `rel : N → N → N`, with `n ≺ u` when `rel n u` reduces to `0`. "`u` is
accessible" is expressed in `HAO` by a tree certificate
`∃X^O ∀m (FB X m u = 0)`, where `FB` is defined by recursion on `X`.

The order type is replaced by a rank bound `Rk u α`, which needs no classical
reasoning. `HAO_acc_bound`: if `HAO` proves that every number is accessible,
then a single `α` below the Bachmann–Howard ordinal bounds all ranks.
`HAO_TI_scheme_bound`: the same if `HAO` proves the scheme of transfinite
induction along `≺`, since `HAO` proves accessibility progressive (`prog_acc`).

Lean notes: Rocq's section variable `rel` is an explicit argument of the
definitions that use it.
-/

namespace ConstructiveOrdinals.HAOTI

open Ordinal Bachmann SystemTO HowardLower HAO DialecticaO Ty Term Form

/-! ## Ranks -/

mutual
/-- `u` has rank at most `α`: every predecessor has a smaller rank.
Rocq: `Analysis.HAOTI.Rk`. -/
inductive Rk (R : Nat → Nat → Prop) : Nat → Ordinal.{0} → Prop where
  | intro (u : Nat) (α : Ordinal.{0}) : (∀ n, R n u → RkLt R n α) → Rk R u α

/-- `n` has rank below `α`: `∃ β, β < α ∧ Rk R n β`, as a mutual inductive since
Lean rejects nesting `Rk` inside `Exists`. -/
inductive RkLt (R : Nat → Nat → Prop) : Nat → Ordinal.{0} → Prop where
  | intro (n : Nat) (α β : Ordinal.{0}) : β < α → Rk R n β → RkLt R n α
end

/-- Rocq: `Analysis.HAOTI.Rk_mono`. -/
theorem Rk_mono {R : Nat → Nat → Prop} {u : Nat} {α α' : Ordinal.{0}} (H : Rk R u α) (Hα : α ≤ α') :
    Rk R u α' := by
  cases H with
  | intro _ _ H =>
    exact .intro _ _ fun n hn => match H n hn with
      | .intro _ _ β hβ hR => .intro _ _ β (lt_of_lt_of_le hβ Hα) hR

/-! ## Evaluation to numerals -/

/-- Rocq: `Analysis.HAOTI.star_zero_transfer`. -/
theorem star_zero_transfer {M M' : Term} (HT : Typing [] M' TN) (Hs : Star M M') (H0 : Star M (num 0)) :
    Star M' (num 0) := by
  obtain ⟨k, Hk⟩ := T_eval HT
  have E := star_num_unique H0 (star_trans Hs Hk)
  rw [E]; exact Hk

/-! ## The certificate checker -/

/-- Rocq: `Analysis.HAOTI.C3`. -/
def C3 : Ty := TAr TN (TAr TN TN)

/-- Rocq: `Analysis.HAOTI.P1m`. -/
def P1m (m : Term) : Term := pi1 TN TN (HowardLower.ST m)
/-- Rocq: `Analysis.HAOTI.P2m`. -/
def P2m (m : Term) : Term := pi2 TN TN (HowardLower.ST m)

/-- Rocq: `Analysis.HAOTI.wt_P1m`. -/
theorem wt_P1m {Γ : Nat → Ty} {m : Term} (H : Wt Γ m TN) : Wt Γ (P1m m) TN :=
  wt_pi1 (wt_iterN H (typing_wt typing_STEPP _) (wt_tpair .Z .Z))

/-- Rocq: `Analysis.HAOTI.wt_P2m`. -/
theorem wt_P2m {Γ : Nat → Ty} {m : Term} (H : Wt Γ m TN) : Wt Γ (P2m m) TN :=
  wt_pi2 (wt_iterN H (typing_wt typing_STEPP _) (wt_tpair .Z .Z))

/-- Rocq: `Analysis.HAOTI.P1m_red`. -/
theorem P1m_red (m : Nat) : Star (P1m (num m)) (num (enum m).1) := star_pi1' _ _ (ST_red m)

/-- Rocq: `Analysis.HAOTI.P2m_red`. -/
theorem P2m_red (m : Nat) : Star (P2m (num m)) (num (enum m).2) := star_pi2' _ _ (ST_red m)

/-- Rocq: `Analysis.HAOTI.tsub_P1m`. -/
theorem tsub_P1m (ρ : Nat → Term) (m : Term) : tsub ρ (P1m m) = P1m (tsub ρ m) := by
  show pi1 TN TN (iterN NN (tsub ρ m) (tsub ρ STEPP) (tsub ρ (tpair TN TN Zc Zc))) = _
  rw [typing_closed typing_STEPP]; rfl

/-- Rocq: `Analysis.HAOTI.tsub_P2m`. -/
theorem tsub_P2m (ρ : Nat → Term) (m : Term) : tsub ρ (P2m m) = P2m (tsub ρ m) := by
  show pi2 TN TN (iterN NN (tsub ρ m) (tsub ρ STEPP) (tsub ρ (tpair TN TN Zc Zc))) = _
  rw [typing_closed typing_STEPP]; rfl

/-- Rocq: `Analysis.HAOTI.fvb_P1m`. -/
theorem fvb_P1m {j : Nat} {m : Term} (H : fvb j m) : fvb j (P1m m) :=
  ⟨trivial, ⟨⟨trivial, H⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial, typing_fvb typing_STEPP j⟩

/-- Rocq: `Analysis.HAOTI.fvb_P2m`. -/
theorem fvb_P2m {j : Nat} {m : Term} (H : fvb j m) : fvb j (P2m m) :=
  ⟨trivial, ⟨⟨trivial, H⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial, typing_fvb typing_STEPP j⟩

/-- Rocq: `Analysis.HAOTI.BASEB`. -/
def BASEB : Term := Lam TN [] (Lam TN [TN] (num 1))

/-- Rocq: `Analysis.HAOTI.typing_BASEB`. -/
theorem typing_BASEB : Typing [] BASEB C3 :=
  typing_of_wt (wt_Lam (wt_Lam (typing_wt (typing_num [] 1) _))) (by decide)

/-- `STEPB f r m u = if rel n u = 0 then r n m' n else 0`, `(n, m')` the pair
coded by `m`. Rocq: `Analysis.HAOTI.STEPB`. -/
def STEPB (rel : Term) : Term :=
  Lam (TAr TN TO) [] (Lam (TAr TN C3) [TAr TN TO] (Lam TN [TAr TN C3, TAr TN TO]
    (Lam TN [TN, TAr TN C3, TAr TN TO]
      (caseN TN (app TN (app TN rel (P1m (var 1))) (var 0))
        (app TN (app TN (app TN (var 2) (P1m (var 1))) (P2m (var 1))) (P1m (var 1)))
        (Kt TN TN Zc)))))

section certificates

variable {rel : Term}

/-- Rocq: `Analysis.HAOTI.typing_STEPB`. -/
theorem typing_STEPB (Hrel : Typing [] rel (TAr TN (TAr TN TN))) : Typing [] (STEPB rel) (GO C3) :=
  have H1 := typing_STEPP
  typing_of_wt (wt_Lam (wt_Lam (wt_Lam (wt_Lam (wt_caseN
    (.app _ _ _ _ (.app _ _ _ _ (typing_wt Hrel _) (wt_P1m (wt_var' rfl))) (wt_var' rfl))
    (.app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (wt_var' rfl) (wt_P1m (wt_var' rfl))) (wt_P2m (wt_var' rfl)))
      (wt_P1m (wt_var' rfl)))
    (wt_Kt _ .Z))))))
    (by unfold STEPB P1m P2m HowardLower.ST; fvb_tac)

variable (rel)

/-- Rocq: `Analysis.HAOTI.FBi`. -/
def FBi (w : Term) : Term := roapp C3 w BASEB (STEPB rel)

/-- Rocq: `Analysis.HAOTI.FBapp`. -/
def FBapp (w : Term) (m u : Nat) : Term := app TN (app TN (FBi rel w) (num m)) (num u)

variable {rel}

/-- Rocq: `Analysis.HAOTI.typing_FBi`. -/
theorem typing_FBi (Hrel : Typing [] rel (TAr TN (TAr TN TN))) {w : Term} (H : Typing [] w TO) :
    Typing [] (FBi rel w) C3 :=
  typing_roapp H typing_BASEB (typing_STEPB Hrel)

/-- Rocq: `Analysis.HAOTI.typing_FBapp`. -/
theorem typing_FBapp (Hrel : Typing [] rel (TAr TN (TAr TN TN))) {w : Term} (m u : Nat) (H : Typing [] w TO) :
    Typing [] (FBapp rel w m u) TN :=
  .app _ _ _ _ (.app _ _ _ _ (typing_FBi Hrel H) (typing_num [] m)) (typing_num [] u)

/-- Rocq: `Analysis.HAOTI.FBapp_star`. -/
theorem FBapp_star {w w' : Term} (m u : Nat) (H : Star w w') : Star (FBapp rel w m u) (FBapp rel w' m u) :=
  star_app_l _ _ (star_app_l _ _ (roapp_star _ _ _ H))

/-- Rocq: `Analysis.HAOTI.FBapp_ZO`. -/
theorem FBapp_ZO (m u : Nat) : Star (FBapp rel ZOc m u) (num 1) :=
  star_trans (star_app_l _ _ (star_app_l _ _ (roapp_ZO _ _ _))) (beta2 TN TN (num 1) TN TN (num m) (num u))

/-- One step of the checker at `Sup F`, for a predecessor `n ≺ u`.
Rocq: `Analysis.HAOTI.FBapp_Sup`. -/
theorem FBapp_Sup (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (F : Term) (m u n m' : Nat)
    (Hm : enum m = (n, m')) (Hnu : Star (app TN (app TN rel (num n)) (num u)) (num 0)) :
    Star (FBapp rel (SupT F) m u) (FBapp rel (app TN F (num n)) m' n) := by
  let r := rfapp C3 F BASEB (STEPB rel)
  let body := caseN TN (app TN (app TN rel (P1m (var 1))) (var 0))
    (app TN (app TN (app TN (var 2) (P1m (var 1))) (P2m (var 1))) (P1m (var 1))) (Kt TN TN Zc)
  have h1 := beta3 (TAr TN TO) (TAr TN C3) TN (Lam TN [TN, TAr TN C3, TAr TN TO] body) (TAr TN TO) (TAr TN C3) TN
    F r (num m)
  have h2 := star_Lam TN [TN, TAr TN C3, TAr TN TO] body (ins 0 (num m) (ins 0 r (ins 0 F var))) TN (num u)
  have e : tsub (ins 0 (num u) (ins 0 (num m) (ins 0 r (ins 0 F var)))) body =
      caseN TN (app TN (app TN rel (P1m (num m))) (num u))
        (app TN (app TN (app TN r (P1m (num m))) (P2m (num m))) (P1m (num m))) (Kt TN TN Zc) := by
    show caseN TN (app TN (app TN (tsub _ rel) (tsub _ (P1m (var 1)))) _)
      (app TN (app TN (app TN _ (tsub _ (P1m (var 1)))) (tsub _ (P2m (var 1)))) (tsub _ (P1m (var 1)))) _ = _
    rw [typing_closed Hrel, tsub_P1m, tsub_P2m]; rfl
  rw [e] at h2
  have H1 : Star (P1m (num m)) (num n) := by have := P1m_red m; rw [Hm] at this; exact this
  have H2 : Star (P2m (num m)) (num m') := by have := P2m_red m; rw [Hm] at this; exact this
  refine star_trans (star_app_l _ _ (star_app_l _ _ (roapp_Sup _ _ _ _))) ?_
  refine star_trans (star_app_l _ _ h1) (star_trans h2 ?_)
  refine star_trans (star_caseN TN _ _ (star_trans (star_app_l _ _ (star_app_r _ _ H1)) Hnu))
    (star_trans (caseN_0 _ _ _) ?_)
  exact star_app _ (star_app _ (star_trans (star_app_r _ _ H1) (rfapp_num _ _ _ _ n)) H2) H1

variable (rel)

/-- Rocq: `Analysis.HAOTI.Rrel`. -/
def Rrel (n u : Nat) : Prop := Star (app TN (app TN rel (num n)) (num u)) (num 0)

variable {rel}

/-- A tree that certifies `u` bounds its rank. Rocq: `Analysis.HAOTI.cert_Rk`. -/
theorem cert_Rk (Hrel : Typing [] rel (TAr TN (TAr TN TN))) :
    ∀ w, Typing [] w TO → ∀ u, (∀ m, Star (FBapp rel w m u) (num 0)) → Rk (Rrel rel) u (term_height w) := by
  refine O_ind _ ?_ ?_ ?_
  · intro w w' Hs Hw IH u H
    rw [← term_height_star Hs Hw]
    exact IH u fun m => star_zero_transfer (typing_FBapp Hrel m u (typing_star Hs Hw)) (FBapp_star m u Hs) (H m)
  · intro u H
    exact absurd (star_num_unique (H 0) (FBapp_ZO 0 u)) (fun h => Nat.noConfusion h)
  · intro F HF IH u H
    refine .intro _ _ fun n Hn => .intro _ _ (term_height (app TN F (num n))) (term_height_Sup_lt _ n HF)
      (IH n n fun m' => ?_)
    obtain ⟨m, Hm⟩ := enum_onto n m'
    exact star_zero_transfer (typing_FBapp Hrel m' n (.app _ _ _ _ HF (typing_num [] n)))
      (FBapp_Sup Hrel F m u n m' Hm Hn) (H m)

/-! ## The accessibility sentence of HAO -/

variable (rel)

/-- Rocq: `Analysis.HAOTI.FBt`. -/
def FBt : Term := Lam TO [] (FBi rel (var 0))

variable {rel}

/-- Rocq: `Analysis.HAOTI.typing_FBt`. -/
theorem typing_FBt (Hrel : Typing [] rel (TAr TN (TAr TN TN))) : Typing [] (FBt rel) (TAr TO C3) :=
  have H1 := typing_BASEB
  have H2 := typing_STEPB Hrel
  typing_of_wt (wt_Lam (wt_roapp (wt_var' rfl) (typing_wt H1 _) (typing_wt H2 _))) (by unfold FBt FBi; fvb_tac)

/-- Rocq: `Analysis.HAOTI.FBt_red`. -/
theorem FBt_red (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (w : Term) : Star (app TO (FBt rel) w) (FBi rel w) := by
  have h := beta TO [] (FBi rel (var 0)) TO w
  have e : tsub (ins 0 w var) (FBi rel (var 0)) = FBi rel w := by
    show roapp _ _ (tsub _ BASEB) (tsub _ (STEPB rel)) = _
    rw [typing_closed typing_BASEB, typing_closed (typing_STEPB Hrel)]; rfl
  rw [e] at h
  exact h

variable (rel)

/-- Rocq: `Analysis.HAOTI.accMatrix`. -/
def accMatrix : tm := app TN (app TN (app TO (FBt rel) (tv 1)) (tv 0)) (tv 2)

/-- `∀u ∃X^O ∀m (FB X m u = 0)`: every number is accessible. Rocq: `Analysis.HAOTI.AccAll`. -/
def AccAll : Form := .all sN (.ex sO (.all sN (.eq (accMatrix rel) tz)))

variable {rel}

/-- Rocq: `Analysis.HAOTI.wt_accMatrix`. -/
theorem wt_accMatrix (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (Δ : Nat → sort) :
    wsort (scons sN (scons sO (scons sN Δ))) (accMatrix rel) sN :=
  .app _ _ _ _ (.app _ _ _ _ (.app _ _ _ _ (typing_wt (typing_FBt Hrel) _) (ws_v' rfl)) (ws_v' rfl)) (ws_v' rfl)

/-- Rocq: `Analysis.HAOTI.HAO_acc_bound`. -/
theorem HAO_acc_bound (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (Δ : Nat → sort) (H : HAO Δ [] (AccAll rel)) :
    ∃ α, α < BachmannHoward.{0} ∧ ∀ u, Rk (Rrel rel) u α := by
  obtain ⟨t, _, Ht, _, HR⟩ := HAO_sound H (fun _ h => nomatch h)
  let ns := fun j => zero (sty (Δ j))
  have Hn : Ns Δ ns := fun _ => typing_zero _
  let T := tsub ns t
  have HT : Typing [] T (TAr TN (TPr TO (TAr TN TN))) := inst_t Ht .nil Hn
  let Gt := fun u => pi1 TO (TAr TN TN) (app TN T (num u))
  have HGt : ∀ u, Typing [] (Gt u) TO := fun u => typing_pi1 (.app _ _ _ _ HT (typing_num [] u))
  have Hcert : ∀ u m, Star (FBapp rel (Gt u) m u) (num 0) := by
    intro u m
    let y := tpair TN (TPr TN TN) (num u) (tpair TN TN (num m) Zc)
    have Hy : Typing [] y (TPr TN (TPr TN TN)) :=
      .app _ _ _ _ (.app _ _ _ _ (.P _ _) (typing_num [] u))
        (.app _ _ _ _ (.app _ _ _ _ (.P _ _) (typing_num [] m)) .Z)
    have HD : Dsem (AccAll rel) T y ns := HR [] y ns .nil Hy Hn (fun i _ hB => by cases i <;> cases hB)
    have HD1 := (D_all sN _ _ y ns).1 HD
    have HD2 := (D_ex sO _ _ _ _).1 HD1
    have HD3 := (D_all sN _ _ _ _).1 HD2
    let u3 := pi1 TN (TPr TN TN) y
    let X3 := pi1 TO (TAr TN TN) (app TN T u3)
    let m3 := pi1 TN TN (pi2 TN (TPr TN TN) y)
    have Hu3 : Typing [] u3 TN := typing_pi1 Hy
    have HX3 : Typing [] X3 TO := typing_pi1 (.app _ _ _ _ HT Hu3)
    have Hm3 : Typing [] m3 TN := typing_pi1 (typing_pi2 Hy)
    have Hns3 : Ns (scons sN (scons sO (scons sN Δ))) (prepend [m3] (prepend [X3] (prepend [u3] ns))) :=
      Ns_cons (s := sN) Hm3 (Ns_cons (s := sO) HX3 (Ns_cons (s := sN) Hu3 Hn))
    obtain ⟨k, Hk, Hz⟩ := (D_eq _ _ _ _ Hns3 (wt_accMatrix Hrel Δ) .Z).1 HD3
    have Ek : k = 0 := num_inj (star_from_num (n := 0) Hz)
    subst Ek
    have e : tsub (prepend [m3] (prepend [X3] (prepend [u3] ns))) (tr (accMatrix rel)) =
        app TN (app TN (app TO (FBt rel) X3) m3) u3 := by
      show app TN (app TN (app TO (tsub _ (FBt rel)) _) _) _ = _
      rw [typing_closed (typing_FBt Hrel)]; rfl
    rw [e] at Hk
    have Eu : Star u3 (num u) := star_pi1 _ _ _ _ _ _
    refine star_zero_transfer (typing_FBapp Hrel m u (HGt u)) ?_ Hk
    refine star_app _ (star_app _ ?_ ?_) Eu
    · exact star_trans (FBt_red Hrel X3) (roapp_star _ _ _ (star_app_r _ _ (star_app_r _ _ Eu)))
    · exact star_trans (star_app_r _ _ (star_pi2 _ _ _ _ _ _)) (star_pi1 _ _ _ _ _ _)
  -- a uniform bound
  let G := COMP TN (TPr TO (TAr TN TN)) TO (P1c TO (TAr TN TN)) T
  have HG : Typing [] G (TAr TN TO) := typing_COMP (.P1 _ _) HT
  refine ⟨term_height (SupT G), height_below_BHO (typing_SupT HG), fun u => ?_⟩
  exact Rk_mono (cert_Rk Hrel (Gt u) (HGt u) u (Hcert u))
    (le_of_lt (Sup_branch u HG (COMP_red _ _ _ _ _ _ _)))

/-! ## Transfinite induction for `≺` (part b)

`TIF A` is the scheme of transfinite induction along `≺` for the formula `A`
(free variable `0`): progressiveness implies `∀u A(u)`. Its instance at `Acc`
gives `AccAll`, since `Acc` is provably progressive (`prog_acc`: choice and
`Sup` build the certificate). -/

variable (rel)

/-- Rocq: `Analysis.HAOTI.Rt`. -/
def Rt (x y : tm) : tm := app TN (app TN rel x) y
/-- Rocq: `Analysis.HAOTI.FBA`. -/
def FBA (X m u : tm) : tm := app TN (app TN (app TO (FBt rel) X) m) u
/-- Rocq: `Analysis.HAOTI.Acc`. -/
def Acc : Form := .ex sO (.all sN (.eq (accMatrix rel) tz))

/-- Rocq: `Analysis.HAOTI.subn`. -/
def subn : Nat → tm
  | 0 => tv 0
  | i + 1 => tv (i + 2)

/-- Rocq: `Analysis.HAOTI.Prog`. -/
def Prog (A : Form) : Form :=
  .all sN (.imp (.all sN (.imp (.eq (Rt rel (tv 0) (tv 1)) tz) (fsubst subn A))) A)

/-- Rocq: `Analysis.HAOTI.TIF`. -/
def TIF (A : Form) : Form := .imp (Prog rel A) (.all sN A)

/-- Rocq: `Analysis.HAOTI.aBr`. -/
def aBr (f p q : tm) : tm := app TN (app TN (FBi rel (app TN f p)) q) p

/-- Rocq: `Analysis.HAOTI.bBr`. -/
def bBr : tm := Kt TN TN Zc

/-- Rocq: `Analysis.HAOTI.HypH`. -/
def HypH : Form :=
  .all sN (.imp (.eq (app TN (app TN rel (var 0)) (var 1)) Zc)
    (.ex sO (.all sN (.eq (app TN (app TN (app TO (FBt rel) (var 1)) (var 0)) (var 2)) Zc))))

/-- Rocq: `Analysis.HAOTI.Bf`. -/
def Bf : Form :=
  .imp (.eq (app TN (app TN rel (var 1)) (var 2)) Zc)
    (.all sN (.eq (app TN (app TN (app TO (FBt rel) (var 1)) (var 0)) (var 2)) Zc))

variable {rel}

/-- Rocq: `Analysis.HAOTI.tsub_FBi`. -/
theorem tsub_FBi (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (ρ : Nat → Term) (w : Term) :
    tsub ρ (FBi rel w) = FBi rel (tsub ρ w) := by
  show roapp _ _ (tsub _ BASEB) (tsub _ (STEPB rel)) = _
  rw [typing_closed typing_BASEB, typing_closed (typing_STEPB Hrel)]; rfl

/-- Rocq: `Analysis.HAOTI.tsub_aBr`. -/
theorem tsub_aBr (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (ρ : Nat → Term) (f p q : Term) :
    tsub ρ (aBr rel f p q) = aBr rel (tsub ρ f) (tsub ρ p) (tsub ρ q) := by
  show app _ (app _ (tsub _ (FBi rel _)) _) _ = _
  rw [tsub_FBi Hrel]; rfl

/-- Rocq: `Analysis.HAOTI.tsub_bBr`. -/
theorem tsub_bBr (ρ : Nat → Term) : tsub ρ bBr = bBr := rfl

/-- Rocq: `Analysis.HAOTI.wt_FBi`. -/
theorem wt_FBi (Hrel : Typing [] rel (TAr TN (TAr TN TN))) {Γ : Nat → Ty} {w : Term} (H : Wt Γ w TO) :
    Wt Γ (FBi rel w) C3 :=
  wt_roapp H (typing_wt typing_BASEB _) (typing_wt (typing_STEPB Hrel) _)

/-- The checker at `Sup F`, at symbolic arguments. -/
theorem FB_Sup_red (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (F m u : Term) :
    Star (app TN (app TN (FBi rel (SupT F)) m) u)
      (caseN TN (app TN (app TN rel (P1m m)) u)
        (app TN (app TN (app TN (rfapp C3 F BASEB (STEPB rel)) (P1m m)) (P2m m)) (P1m m)) (Kt TN TN Zc)) := by
  let r := rfapp C3 F BASEB (STEPB rel)
  let body := caseN TN (app TN (app TN rel (P1m (var 1))) (var 0))
    (app TN (app TN (app TN (var 2) (P1m (var 1))) (P2m (var 1))) (P1m (var 1))) (Kt TN TN Zc)
  have h1 := beta3 (TAr TN TO) (TAr TN C3) TN (Lam TN [TN, TAr TN C3, TAr TN TO] body) (TAr TN TO) (TAr TN C3) TN
    F r m
  have h2 := star_Lam TN [TN, TAr TN C3, TAr TN TO] body (ins 0 m (ins 0 r (ins 0 F var))) TN u
  have e : tsub (ins 0 u (ins 0 m (ins 0 r (ins 0 F var)))) body =
      caseN TN (app TN (app TN rel (P1m m)) u)
        (app TN (app TN (app TN r (P1m m)) (P2m m)) (P1m m)) (Kt TN TN Zc) := by
    show caseN TN (app TN (app TN (tsub _ rel) (tsub _ (P1m (var 1)))) _)
      (app TN (app TN (app TN _ (tsub _ (P1m (var 1)))) (tsub _ (P2m (var 1)))) (tsub _ (P1m (var 1)))) _ = _
    rw [typing_closed Hrel, tsub_P1m, tsub_P2m]; rfl
  rw [e] at h2
  exact star_trans (star_app_l _ _ (star_app_l _ _ (roapp_Sup _ _ _ _))) (star_trans (star_app_l _ _ h1) h2)

/-- The checker at `Sup f`, at a symbolic `m`. Rocq: `Analysis.HAOTI.conv_FBA_Sup`. -/
theorem conv_FBA_Sup (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (f m u : tm) :
    OStar (FBA rel (tsup f) m u) (caseN TN (Rt rel (P1m m) u) (aBr rel f (P1m m) (P2m m)) bBr) :=
  ostar_trans (ostar_of_star (star_trans (star_app_l _ _ (star_app_l _ _ (FBt_red Hrel _))) (FB_Sup_red Hrel f m u)))
    (ostar_app_l _ _ (ostar_app_r _ _ (ostar_app_l _ _ (ostar_app_l _ _ (ostar_one (.RF _ _ _ _ _ _ _ _))))))

/-- Rocq: `Analysis.HAOTI.conv_case0`. -/
theorem conv_case0 (a b : tm) : OStar (caseN TN Zc a b) a := ostar_of_star (caseN_0 _ _ _)

/-- Rocq: `Analysis.HAOTI.conv_caseS`. -/
theorem conv_caseS (j a : tm) : OStar (caseN TN (app TN Suc j) a bBr) Zc :=
  ostar_trans (ostar_one (.RS _ _ _ _ _ _ _))
    (ostar_of_star (.step _ _ _ (.l _ _ _ _ (.S _ _ _ _ _ _ _ _ _))
      (.step _ _ _ (.l _ _ _ _ (.l _ _ _ _ (.K _ _ _ _ _ _)))
        (.step _ _ _ (.K _ _ _ _ _ _) (star_one (.K _ _ _ _ _ _))))))

/-- Rocq: `Analysis.HAOTI.h_case_congr`. -/
theorem h_case_congr {Δ : Nat → sort} {Γ : List Form} {z z' a b : tm} (Hz : wsort Δ z sN) (Ha : wsort Δ a sN)
    (Hb : wsort Δ b (TAr TN sN)) (H : Prov Δ Γ (.eq z z')) :
    Prov Δ Γ (.eq (caseN TN z a b) (caseN TN z' a b)) := by
  have E : ∀ r, tsubst (inst1 r) (caseN TN (var 0) (tsubst shiftSub a) (tsubst shiftSub b)) = caseN TN r a b := by
    intro r
    show caseN TN r (tsubst (inst1 r) (tsubst shiftSub a)) (tsubst (inst1 r) (tsubst shiftSub b)) = _
    rw [tsub_inst1_shift, tsub_inst1_shift]
  have h := h_congr Γ (K := caseN TN (var 0) (tsubst shiftSub a) (tsubst shiftSub b))
    (wt_caseN (ws_v' rfl) (wsort_shift Δ sN Ha) (wsort_shift Δ sN Hb)) Hz H
  rw [E, E] at h
  exact h

set_option hygiene false in
/-- Normalize substitutions in formulas, through the closed constants. -/
macro "fs" : tactic => `(tactic| repeat ((fail_if_success done); first
  | dsimp only [Prog, Acc, HypH, Bf, accMatrix, subn, Rt, FBA, sub1, fshift, fsubst, up, inst1,
      shiftSub, acSub, tsubst, tsub, tsub_caseN, tsub_Kt, bBr, List.map, Form.neg, tv, tz, ts, tzO, tsup] at *
  | rw [typing_closed Hrel] at *
  | rw [typing_closed (typing_FBt Hrel)] at *
  | rw [tsub_P1m] at *
  | rw [tsub_P2m] at *
  | rw [tsub_aBr Hrel] at *))

set_option hygiene false in
/-- Well-sortedness and well-formedness goals. -/
macro "ws" : tactic => `(tactic| (try dsimp only [wf, aBr, bBr, Rt, FBA, wsort] at *) <;> repeat ((fail_if_success done); first
  | exact trivial
  | exact ws_v' rfl
  | exact typing_wt Hrel _
  | exact typing_wt (typing_FBt Hrel) _
  | exact .Z | exact .ZO | exact .Suc | exact .Sup
  | apply wt_P1m | apply wt_P2m | apply wt_FBi Hrel | apply wt_caseN | apply wt_Kt
  | refine ⟨?_, ?_⟩
  | apply Wt.app))

/-- Accessibility is progressive. Rocq: `Analysis.HAOTI.prog_acc`. -/
theorem prog_acc (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (Δ : Nat → sort) : Prov Δ [] (Prog rel (Acc rel)) := by
  refine .allI _ _ _ _ ?_
  fs
  refine .impI _ _ _ _ (by ws) ?_
  fs
  -- Step 1: every predecessor has a certificate, or anything does
  have HL1 : Prov (scons sN Δ) [HypH rel] (.all sN (.ex sO (Bf rel))) := by
    refine .allI _ _ _ _ ?_
    fs
    refine .orE _ _ _ _ _ (h_cases _ _ (k := app TN (app TN rel (var 0)) (var 1)) (by ws)) ?_ ?_
    · -- `n ≺ u`: use the hypothesis
      fs
      refine .exE _ _ sO (.all sN (.eq (app TN (app TN (app TO (FBt rel) (var 1)) (var 0)) (var 2)) Zc)) _ ?_ ?_
      · refine .impE _ _ (.eq (app TN (app TN rel (var 0)) (var 1)) Zc) _ ?_ (.hyp _ _ _ (.head _))
        refine h_allE _ sN _ (tv 0) (ws_v' rfl) (.hyp _ _ _ (.tail _ (.head _))) ?_
        fs
      · fs
        refine h_exI _ sO _ (tv 0) (ws_v' rfl) (by ws) ?_
        fs
        refine .impI _ _ _ _ (by ws) ?_
        exact .hyp _ _ _ (.tail _ (.head _))
    · -- otherwise: `0_O`, and the premise is absurd
      fs
      refine .exE _ _ sN _ _ (.hyp _ _ _ (.head _)) ?_
      fs
      refine h_exI _ sO _ tzO .ZO (by ws) ?_
      fs
      refine .impI _ _ _ _ (by ws) ?_
      refine .botE _ _ _ (by ws) ?_
      refine .impE _ _ _ _ (.succNe _ _ (var 0) (ws_v' rfl)) ?_
      refine h_trans _ (t := app TN (app TN rel (var 1)) (var 2)) (by ws) ?_ (.hyp _ _ _ (.head _))
      exact h_sym _ (by ws) (.hyp _ _ _ (.tail _ (.head _)))
  -- Step 2: choice gives a sequence of certificates
  have HL2 : Prov (scons sN Δ) [HypH rel] (.ex (TAr sN sO) (.all sN (fsubst (acSub sN) (Bf rel)))) :=
    .impE _ _ _ _ (.ac _ _ sN sO _ (by unfold Bf; ws)) HL1
  refine .exE _ _ _ _ _ HL2 ?_
  fs
  -- Step 3: `Sup f` certifies `u`
  refine h_exI _ sO _ (tsup (var 0)) (.app _ _ _ _ .Sup (ws_v' rfl)) (by ws) ?_
  fs
  refine .allI _ _ _ _ ?_
  fs
  -- m = var 0, f = var 1, u = var 2
  refine h_trans _ (t := caseN TN (Rt rel (P1m (var 0)) (var 2)) (aBr rel (var 1) (P1m (var 0)) (P2m (var 0))) bBr)
    (by ws) (h_conv _ (by ws) (by ws) (conv_FBA_Sup Hrel _ _ _)) ?_
  refine .orE _ _ _ _ _ (h_cases _ _ (k := app TN (app TN rel (P1m (var 0))) (var 2)) (by ws)) ?_ ?_
  · -- the predecessor is certified by the branch `f n`
    fs
    refine h_trans _ (t := caseN TN Zc (aBr rel (var 1) (P1m (var 0)) (P2m (var 0))) bBr) (by ws)
      (h_case_congr (by ws) (by ws) (by ws) (.hyp _ _ _ (.head _))) ?_
    refine h_trans _ (t := aBr rel (var 1) (P1m (var 0)) (P2m (var 0))) (by ws)
      (h_conv _ (by ws) (by ws) (conv_case0 _ _)) ?_
    refine h_trans _ (t := FBA rel (app sN (var 1) (P1m (var 0))) (P2m (var 0)) (P1m (var 0))) (by ws)
      (h_sym _ (by ws) (h_conv _ (by ws) (by ws)
        (ostar_app_l _ _ (ostar_app_l _ _ (ostar_of_star (FBt_red Hrel _)))))) ?_
    refine h_allE _ sN (.eq (FBA rel (app sN (var 2) (P1m (var 1))) (var 0) (P1m (var 1))) tz) (P2m (var 0))
      (wt_P2m (ws_v' rfl)) ?_ ?_
    · refine .impE _ _ (.eq (app TN (app TN rel (P1m (var 0))) (var 2)) Zc) _ ?_ (.hyp _ _ _ (.head _))
      refine h_allE _ sN _ (P1m (var 0)) (wt_P1m (ws_v' rfl)) (.hyp _ _ _ (.tail _ (.head _))) ?_
      fs
    · fs
  · -- no predecessor: the checker answers `0`
    fs
    refine .exE _ _ sN _ _ (.hyp _ _ _ (.head _)) ?_
    fs
    refine h_trans _ (t := caseN TN (app TN Suc (var 0)) (aBr rel (var 2) (P1m (var 1)) (P2m (var 1))) bBr) (by ws)
      (h_case_congr (by ws) (by ws) (by ws) (.hyp _ _ _ (.head _))) ?_
    exact h_conv _ (by ws) (by ws) (conv_caseS _ _)

/-- If `HAO` proves transfinite induction along `≺` for the formula `Acc`, all
ranks are bounded below the Bachmann–Howard ordinal. Rocq: `Analysis.HAOTI.HAO_TI_bound`. -/
theorem HAO_TI_bound (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (Δ : Nat → sort) (H : HAO Δ [] (TIF rel (Acc rel))) :
    ∃ α, α < BachmannHoward.{0} ∧ ∀ u, Rk (Rrel rel) u α :=
  HAO_acc_bound Hrel Δ (.impE _ _ _ _ H (prog_acc Hrel Δ))

/-- In particular if `HAO` proves the scheme of transfinite induction along `≺`
(Howard's Theorem 4.2, upper half). Rocq: `Analysis.HAOTI.HAO_TI_scheme_bound`. -/
theorem HAO_TI_scheme_bound (Hrel : Typing [] rel (TAr TN (TAr TN TN))) (Δ : Nat → sort)
    (H : ∀ A, wf (scons sN Δ) A → HAO Δ [] (TIF rel A)) :
    ∃ α, α < BachmannHoward.{0} ∧ ∀ u, Rk (Rrel rel) u α :=
  HAO_TI_bound Hrel Δ (H _ (by unfold Acc accMatrix; ws))

end certificates

end ConstructiveOrdinals.HAOTI
