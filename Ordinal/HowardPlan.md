# Plan: Howard's T_O and ID₁ⁱ(O), analysed against the Bachmann–Howard ordinal

Status (2026-11-23): milestone 1 DONE (`Analysis/SystemTO.v`). Next:
milestone 2 (model and heights), then the 3a paper design.

Source: W. A. Howard, "A system of abstract constructive ordinals",
JSL 37 (1972), 355–374. **We do not have the paper yet.** Until we do, the
ordinal assignment of milestone 3 is our own reconstruction, built from
Howard 1970 (the method `SystemTCL.v` follows) and Bachmann's φ. File docs
must say so. When the paper arrives, compare it with our design and
record the differences here.

## Scope (user's decisions)

- **Theory:** intuitionistic ID₁ⁱ(O), Howard's route. Classical ID₁
  (ω-logic with Buchholz's Ω-rule and collapsing) is a **later phase**.
  It is not dropped.
- **SN method:** a Howard-style decreasing measure (`SystemTCL.v`'s
  vectors, with entries changed to Bachmann notations). If 3a shows this
  can't be completed, **ask** before switching to Tait-style infinitary
  terms with collapsing.
- **Lower bound:** closed T_O terms of type O have heights cofinal in BHO.
  Transfinite induction inside ID₁ⁱ is not planned.

## Milestones

1. **`Analysis/SystemTO.v`: DONE.**
   - Types `TN | TO | TAr | TPr`.
   - New constants: `ZOc`, `Supc`, and `ROc C : O → C → GO C → C`, where
     `GO C = (N→O)→(N→C)→C`.
   - `R^O` fires on the constructors: `st_RO0`, and
     `st_ROS : R^O (Sup f) a b ⇒ rostep C f a b = b f (rof C f a b)`.
     `rof` is the S/K term for `λn. R^O (f n) a b` (`star_rof`).
   - Metatheory: `subject_reduction` and `confluence` (Takahashi, with
     `cd`).
   - Values: `value` has `v_RO1`/`v_RO2` require a value argument, plus
     `value_O` and `closed_normal_value`.
   - `T_value_of_SN` and `O_value_of_SN` take SN as a hypothesis.
   - Derived functions: `Jt` (`Jt_0`, `Jt_S`) and `deltat` (`deltat_0`,
     `deltat_Sup`).
   - All axiom-free.
2. **`Analysis/SystemTOModel.v`.**
   - Rocq-type model: N = nat, O = Brouwer trees, arrows and products as
     usual.
   - `denote`, preserved by `step`.
   - `height : tree → Ord`, `term_height`, and `Hts := sup` of the term
     heights.
3. **`Analysis/HowardMeasure.v`.**
   - **3a, paper design (go/no-go checkpoint):** record it here before
     writing proofs.
   - **3b:** index arithmetic on `BIdx`, and monotonicity of the collapse.
   - **3c:** `step_decreases`, `typed_SN`, `meas_below_BHO`, and
     `height_below_BHO`.
4. **`Analysis/HAO.v`.**
   - Three-sorted Heyting arithmetic with sorts N, O and F = N→O, the terms
     `f·n`, `sup f`, `0_O`, and O-induction.
   - Open question for the user: the numeric Kleene-𝒪 form (needs formalized
     Kleene application). Proposed as a follow-up, to be confirmed.
5. **`Analysis/DialecticaO.v`.**
   - O-induction is realized by `ROc`.
   - `HAO_sound`, `HAO_consistent`, and extraction of O-witnesses (height
     below BHO).
6. **`Analysis/HowardLower.v`.**
   - `height_cofinal`: Ω-families of `tower n` are coded by functionals at
     the types O_{k+1} = O_k → O_k.
   - `Hts ≈ BachmannHoward`.
7. **Lean port and README.**

## Design notes

- **Why `R^O` needs a constructor argument.** The `R` on N fires only on
  numerals (Howard 1970), so the measure can read off n. `R^O` fires on
  `0_O` and on `Sup f` with `f` arbitrary. The measure must bound
  `R^O (f n) a b` uniformly in n: this is where Ω enters (3a).
- **Values.** `v_RO1`/`v_RO2` carry `value t`, so that
  `closed_normal_value` can show that a stuck `R^O t a b` is impossible.
