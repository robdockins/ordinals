# Plan: Howard's T_O and ID₁ⁱ(O), analysed against the Bachmann–Howard ordinal

Status (2026-11-28): milestones 1–6 DONE: `Hts ≈ BachmannHoward`
(`Analysis/HowardLower.v`). Strong normalization of T_O by
Howard's assignment below the Bachmann–Howard ordinal is proved
(`Analysis/HowardMeasure.v`), and with it the consistency of HAO, now in
finite types (`Analysis/DialecticaO.v`), and the bound on provably existing
trees (`Analysis/HAOBound.v`). Milestone 7 DONE (2026-11-28): every
file is ported to Lean (port map complete, axiom audit clean), and the
READMEs list them. Deferred (user's choice): the lower half of Howard's
Theorem 4.3, HAO's well-ordering proofs below the Bachmann–Howard ordinal.

Source: W. A. Howard, "A system of abstract constructive ordinals",
JSL 37 (1972), 355–374. Read on 2026-11-28; see "Comparison with Howard
1972" at the end of this file.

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
2. **`Analysis/SystemTOModel.v`: DONE.**
   - `tyD` reads types as Rocq types (`tree` = Brouwer trees).
   - `den : term → option {A & tyD A}` is typed by inference, with the
     checks decided by `ty_eq_dec` and UIP_dec, so no axioms.
   - Lemmas: `den_typing`, `den_step`/`den_star` (reduction preserves
     denotations, with no funext needed).
   - Heights: `height` (`tsup f` = `ord nat (height ∘ f)`),
     `term_height`, `term_height_star`, `term_height_Sup`.
   - `Hts := ord CTO term_height`, the strict supremum, with
     `term_height_lt_Hts` and `Hts_least`.
   - Examples: `term_height_Jt` (J n has height n) and `term_height_SupJ`
     (Sup J has height ω).
3. **`Analysis/HowardMeasure.v`.**
   - **3a, paper design: WRITTEN, awaiting the user's go/no-go.** See
     "Milestone 3a design" below.
   - **3b: DONE (2026-11-23).** Three files, all axiom-free:
     - `Notation/BachmannIdxCantor.v`: with Ω read as `Ωs := ε BHO1`, the
       normal indices form a Cantor notation system
       (`BI_has_cantor_decomposition`), so they inherit natural sum,
       product and ω^x with their laws.
       - Decomposition: `Ωs^e·ω^γ = ω^(Ωs·e+γ)`, using `omul1`/`onep` for
         Ω·e and 1+e.
       - Also: `ilt` is sound for the reading `I`, plus `I_lt_ilt` and
         `I_inj`.
     - `Analysis/HowardVectors.v`: SystemTCL's toolkit, made generic over
       any Cantor system.
       - The laws of `ω^w ⊗ y` (monotone, strict) come from term-by-term
         comparison (`shift_aux`), with no interpolants and no EM.
       - Contains `absorb`, `box`, `S_decrease`, `R_decrease`,
         `ROS_decrease`, `RF_decrease`; it replaces `HowardDecrease.v`.
       - **Design change:** the box base stays ω (`wm w y = ω^w ⊗ y`), as
         in TCL. Ω enters only through the entries; base Ω was not needed.
     - `Notation/BachmannCollapse.v`:
       - `coll x = φ_{Ω⊕x}(0)`; `coll_lt`, which is Bachmann's rule through
         `nest_lt'` (needs only `BI_nf`);
       - `coll_zcl`: collapse values are closed under +, ω^x and > 1;
       - coefficient control `Klt_nadd`/`Klt_nmul`/`Klt_oexp`, and
         `coll_nf`.
   - **3c: DONE (2026-11-24).**
     - `SystemTO.v` revised:
       - the constant `Rf` replaces the combinator term `rof` (design O1);
       - `Rf f a b n` fires only on numerals `n` (found during 3c: the
         bound `F(f n) < F'(f)` holds uniformly over numerals only, as for
         Howard's recursor on N);
       - `cd` is written with explicit nested matches and unfolded one
         step at a time (`cd_app_eq`, `cd1`); evarconv/`simpl` on symbolic
         `cd` terms blew up exponentially.
     - `Analysis/HowardMeasure.v`, axiom-free:
       - `meas`, with `lev O = 1`;
       - `Fe` (the collapse as a countable entry, normalized by `normSX`),
         `β`;
       - `meas_Klt` and `gens_below` (the Gen lemma);
       - `β_lt`, `step_decreases` (all rules), `μ_decreases`, `typed_SN`,
         `μ_nf`, `μ_below_BHO`, `T_value`, `O_value`;
       - `term_height_le_μ`, `height_below_BHO`, `Hts_le_BHO` (the upper
         half of `Hts ≈ BachmannHoward`).
4. **`Analysis/HAO.v`: REDONE (2026-11-28) in finite types, axiom-free.**
   - **Flaw in the first version (2026-11-24):** three sorts N, O, F whose
     only atoms were equations between *number* terms, and number terms
     could not mention trees. So no formula could observe a tree: O-induction
     and choice were trivially sound, and the theory was just Heyting
     arithmetic (strength ε₀). Found when stating the witness corollary.
   - **User decision (2026-11-28): finite-type version.** Variables of all
     T_O types; terms are T_O terms with free variables (so `R`, `R^O`,
     `Sup`, `0_O` are in the language); atoms are equations at type N.
     Formulas observe trees through number-valued terms computed by `R^O`.
   - Rules: natural deduction, conversion `p_conv` (`s = t` when s ↦* t;
     gives all defining equations; `p_refl` is derived), Leibniz for
     N-equations, successor axioms, N-induction, O-induction `p_indO`, and
     choice in all types `p_ac` (`∀x^σ ∃y^τ A → ∃f^{σ→τ} ∀x A[f x]`).
     No higher-type equality, no extensionality.
   - The old names (`sort`, `sN`, `sO`, `sF`, `tm`, `ts`, `tzO`, `tsup`,
     `tfap`, `tsubst`, `wsort`) are kept as abbreviations over T_O, so
     `DialecticaO.v` ported with few changes.
   - The term toolkit moved from `DialecticaO.v` to `Analysis/SystemTOTerms.v`.
   - The numeric Kleene-𝒪 form remains a recorded follow-up.
5. **`Analysis/DialecticaO.v`: REDONE (2026-11-28), axiom-free.**
   - `sty`, `Vty`, `tr` are identities. `R_conv` replaces the arithmetic
     realizers (reduction is stable under substitution, `step_tsub`).
     `R_ac` is generalized to all types.
   - `R_indO`: tree induction by `R^O`, correctness by induction on
     `HowardMeasure.μ` (unchanged).
   - Main results: `HAO_sound`, `HAO_consistent : ~ HAO Δ [] Bot`.
   - **Witness corollary (`Analysis/HAOBound.v`):** `HAO_Ex_O_witness` — a
     proof of `∃x^O A` yields a closed tree w with `term_height w <
     BachmannHoward` at which A holds in the Dialectica sense; for an
     equation, `HAO_Ex_O_eq`: both sides evaluate to the same numeral at w.
6. **`Analysis/HowardLower*.v`: design below ("Milestone 6 design").**
   - `height_cofinal`: for each n, a closed T_O functional whose heights
     majorize `bphi powOmega (btower n)`; the index tree is Church-coded
     at a type of level n.
   - `Hts ≈ BachmannHoward`.
7. **Lean port and README.** DONE 2026-11-28 (71e1e6a … 19100ab): all
   seventeen files (`Notation/Bachmann/{IdxCantor,Collapse}.lean` and the
   Analysis files from `SystemTO` to `HAOTI`) ported, axiom free;
   `HAOTI.Rk` is a mutual inductive with `RkLt` in Lean.
   - Done early: `Analysis/HowardVectors.lean` (all 114 declarations, axiom
     free). `SystemTCL` now instantiates `HowardVectors` with the normal V
     forms, in Rocq and in Lean, instead of carrying its own copy of the
     toolkit. In Lean the order laws of `ω^w ⊗ y` also go through
     `shift_aux`: the generic `cantor_nmul_reflects` needs interpolants.
   - Remaining: SystemTO, SystemTOModel, BachmannIdxCantor,
     BachmannCollapse, HowardMeasure, HAO, DialecticaO (and HowardLower).

## Design notes

- **Why `R^O` needs a constructor argument.** The `R` on N fires only on
  numerals (Howard 1970), so the measure can read off n. `R^O` fires on
  `0_O` and on `Sup f` with `f` arbitrary. The measure must bound
  `R^O (f n) a b` uniformly in n: this is where Ω enters (3a).
- **Values.** `v_RO1`/`v_RO2` carry `value t`, so that
  `closed_normal_value` can show that a stuck `R^O t a b` is impossible.

## Milestone 3a design: the ordinal assignment for T_O

Status: proposed (2026-11-23), then implemented. This is our own design:
Howard 1972 does not use a decreasing assignment (see the comparison at
the end of this file).

### Recap: what `SystemTCL.v` does

- Each term gets a vector `meas M : nat → ON`, one entry per type level.
- Application at an argument type of level n is `box n f g`:
  - above level n, the function's entries;
  - at level i ≤ n, `ω^(box (i+1)) ⊗ (f i ⊕ g i)`.
- Special values for the recursor on N:
  - unapplied `R` gets `gen = ω` at the top level of its type, k+2;
  - `R n̄` gets `vspec = n+1` there.
- `step_decreases`: each step gives `decr (lev A)`, meaning at most
  equal at every level up to the type's level, and strictly smaller at
  level 0.
- SN follows by well-founded induction on level 0.
- Two things make the recursor on N work:
  - the step `R (n+1) a b ⇒ b n (R n a b)` leaves `R` *applied to a
    numeral*, so the drop n+2 → n+1 pays for the second copy of b;
  - the numeral is coupled to its special value: `meas (num n) 0 < ω^(n+1)`
    (`num_meas`).

### Three obstructions, and how the design meets them

**O1. The combinator term for `λn. R^O (f n) a b` contains `R^O` unapplied.**
- Milestone 1's contractum is `rostep = b f (rof f a b)`, with
  `rof = S(S(S(K R^O) f)(K a))(K b)`.
- Unapplied `R^O` has to carry a value above every specialized one (the
  analogue of `ω ≥ n+1`), so the contractum would contain that large
  value while the redex contains only a specialized one.
- *Fix:* add a constant
  `Rf_C : (N→O) → C → GO C → N → C`, with steps
  - `R^O (Sup f) a b ⇒ b f (Rf f a b)`,
  - `Rf f a b n ⇒ R^O (f n) a b`.
- Semantics are unchanged: `den (Rf) = λf a b n. treerec (f n) a b`.
- T_O as stated in milestone 1 embeds into the new system, since `Rf` is
  definable there. This changes milestones 1 and 2; see "Changes to
  milestones 1–2" below.

**O2. The specialized values must be countable, so they need a collapse.**
- Unapplied `R^O` and `Rf` get Ω at the top level L of their type.
- Then `R^O t` and `Rf f` need values below Ω that still depend on the
  argument:
  - `F(t) := φ_{Ω ⊕ t₀}(0)`;
  - `F'(f) := φ_{Ω ⊕ β_f}(0)`, with `β_f := Ω^{f₁} ⊗ (f₀ ⊕ Ω^ω)`;
  - here x_i is `meas x i`.
- The two inequalities the steps need:
  - `F(f n) < F'(f) < F(Sup f)`;
  - `F` and `F'` are monotone under steps of their argument.
- These are ilt-inequalities between the indices, transferred through the
  collapse. φ is not monotone in index order in general (a large
  coefficient breaks it). It is monotone under Bachmann's coefficient
  condition, which is `nest_lt` (`Notation/BachmannNotation.v`): if
  `T <ilt T'` and every coefficient of T is below `φ_{T'}(0)`, then
  `φ_T(0) < φ_{T'}(0)`. `nest_lt` only uses `BI_nf` of both indices.
- *Coefficient control (lemma Gen):* every coefficient of every entry of
  `meas x` is built by `⊕` from:
  - the specialized values (generators) of the `R^O s` and `Rf g`
    subterms of x;
  - 1, ω, and numerals.
  
  Every generator subterm s of x has `s₀ <ilt x₀`. By induction on the
  size of s, for any normal T with `Ω ⊕ x₀ ≤ T`, every generator of x is
  below `φ_T(0)`. Hence (`φ_T(0)` being closed under `⊕`) every
  coefficient of `Ω ⊕ x₀` is below it.
- Consequences:
  - each `F(t)` is a *normal* notation (take `T = Ω ⊕ t₀`);
  - every needed inequality has the form "smaller index, generators below
    the target", so `nest_lt` applies.
  
  Generators need no tracking across reduction steps: a new specialized
  value in the reduct, such as `F(d)` after `S R^O g d ⇒ R^O d (g d)`,
  comes from a subterm of the redex, so it is already below the redex's
  collapse.

**O3. Unpacking `Sup f` raises f's level.**
- In TCL, O would sit at level 0, like N. Then `R^O (Sup f)` reads only
  `(Sup f)₀`, while the contractum hands f (type N→O, level 1) to b.
  f's level-1 entry f₁ then appears at level 1 of the contractum but
  nowhere at level 1 of the redex.
- A countable specialized value cannot pay for it: f₁ can exceed Ω^{Ω}
  when f contains unapplied recursors, and the drop `F(Sup f) → F'(f)` only
  gives towers of countable height.
- *Fix:* set `lev O := 1`. Then:
  - `lev (N→O) = 1`, and `Sup f = box 1 ones f` keeps f at levels 0 and 1;
  - `R^O t` is `box 1 (rspec L (F t)) (meas t)`;
  - `Rf f` is `box 1 (rfspec L (F' f)) (meas f)`;
  - `decr (lev O) = decr 1` gives the level-1 monotonicity that the
    right-congruence case for `R^O t` needs.
- Now f sits at the same levels on both sides, and it is larger on the
  redex side (`(Sup f)ᵢ > fᵢ`, i = 0,1). The gap `F'(f) < F(Sup f)` at
  level L only has to pay for duplicating b and f, which is the same job as
  in `R_decrease` and `S_decrease`.

### The assignment

- **Ordinals.** Entries are normal indices (`BIdx`, `BI_nf`): base-Ω
  Cantor normal forms with `BSmall` coefficients.
- **Base of the box.** `wm w y := Ω^w ⊗ y` instead of `ω^w ⊗ y`. Ω^w is
  just `BIC w 1 BIZ`, and `Ω^w ⊗ y` only shifts y's exponents by `⊕ w`, so
  no general index multiplication and no ω^x on indices are needed. Every
  TCL lemma about `wm` uses only properties that hold for any exponential
  base:
  - monotonicity, `x ≤ Ω^x`, `Ω^a ⊗ Ω^b = Ω^{a⊕b}`, distributivity;
  - absorption: finitely many items `≤ Ω^E ⊗ y` sum to `< Ω^L ⊗ y` when
    `E < L`.
- **Levels.** As in TCL, except `lev TO = 1`. L is the top level of the
  types of `R^O_C` and `Rf_C`, both `S (lev (GO C)) = max(3, k+2)`.
- **meas.**
  - The N-recursor is unchanged (`gen`, `vspec`).
  - `ROc C` and `RFc C` get `genΩ`: Ω at L, 1 elsewhere.
  - `app _ (ROc C) t` gets `box 1 (rspec L (F t)) (meas t)`, always: the
    specialized value is used whatever t is, so no "generic" case arises.
  - `app _ (RFc C) f` gets `box 1 (rfspec L (F' f)) (meas f)`.
  - Every other application gets `box (lev A)`.
- **Collapse.** `cμ(M) := BN (Ω ⊕ meas M 0) BZ`, so `F(t) = cμ(t)`.
- **Semantics for the arithmetic.** `I : BIdx → Ord` with Ω read as
  `Ωs := BHO1`, which is an ε-number above every `BS_denote`
  (`BNotation_bounded`):
  `I(Ω^e·c + r) = ω^{Ωs ⊗ I e} ⊗ c ⊕ I r`.
  - The vector lemmas are proved in Ord through I, as TCL does with `sz`.
  - `ilt` on normal forms reflects `<` under I, since all coefficients are
    `< Ωs`. That is how semantic decreases become the `ilt` that `nest_lt`
    needs.

### Proof obligations (3b/3c) and sketches

1. **Index toolkit (3b).**
   - `iadd` (merge, via `BS_nadd` and `cmpI`), `ishift w y = Ω^w ⊗ y`,
     constants; all preserve `BI_nf`.
   - Reflection under I: `I(iadd x y) ≈ I x ⊕ I y` and
     `I(ishift w y) ≈ ω^{Ωs⊗I w} ⊗ I y`.
   - Ord facts needed: `⊗` distributes over `⊕`,
     `ω^a ⊗ ω^b ≈ ω^{a⊕b}`, `Ωs ⊗ (a⊕b) ≈ Ωs⊗a ⊕ Ωs⊗b`. Some may need
     proving from `NaturalProduct.v`.
   - `ilt ↔ <` under I for normal indices; `Klt z` preserved by `iadd` and
     `ishift` when z is closed under `⊕`.
2. **Vector layer.** Port `vec`, `box`, `absorb`, `S_decrease` and
   `R_decrease` to index entries. Preferably state them once, for an
   abstract base: a strictly monotone exp with the laws above, and
   instantiate.
3. **New combinatorial lemmas.**
   - `ROS_decrease`: the redex `box (L-1) (box k (box 1 (rspec F) S) A) B`
     dominates the contractum `box k₁ (box 1 B Fv) (box (L-1) (box k
     (box 1 (rfspec F') Fv) A) B)` at levels ≤ k = lev C, strictly at
     level 0. Hypotheses: `F' < F`, and `Sᵢ ≥ Ω ⊗ (1 ⊕ Fvᵢ)` (i = 0,1).
     Here S stands for `meas (Sup f)` and Fv for `meas f`.
   - `RF_decrease`: the redex `box 0 (box (L-1) (box k (box 1 (rfspec F')
     Fv) A) B) Nv` dominates the contractum `box (L-1) (box k (box 1 (rspec
     F) (box 0 Fv Nv)) A) B`. Hypotheses: `F < F'`, numeral bound
     `Nv₀ < Ω^ω`, and `Ω^{M₁} ≤ Ω ⊗ M₀` for every vector, to bound the
     factor `Ω^{f₁}` in `(f n)₀`.
   - Both have the shape of `R_decrease` (one Ω-power gap at level L-1,
     propagated down, absorbing finitely many additive copies).
4. **Gen** (O2), and **collapse monotonicity**: if `x₀' <ilt x₀` and the
   generators of x' are below `cμ(x)`, then `cμ(x') < cμ(x)`.
5. **`step_decreases`** for all rules, as in TCL, plus:
   - `meas_app_le`: `rspec`/`rfspec ≤ genΩ`;
   - the right-congruence cases for `R^O t` and `Rf f` (F, F' monotone).
6. **Main results.**
   - `cμ(M') < cμ(M)` for every step, so `typed_SN` follows by
     well-founded induction on `BS_denote (cμ M) < BHO1 ≈ BachmannHoward`.
     This is TI on notations below BHO.
   - `height_below_BHO`: `height (den t) ≤ BS_denote (cμ t)`, by induction
     on `cμ`, using `F(f n) < F'(f) < F(Sup f)`.

### Risks, cheapest falsification first

1. **`ROS_decrease`, `RF_decrease`: DONE (2026-11-23),
   `Analysis/HowardDecrease.v`, now generic in `Analysis/HowardVectors.v`.**
   - Proved over `SystemTCL`'s own toolkit (`ON`, base ω, `box`, `wm`,
     `absorb`). They use only laws that base Ω shares, so they port when
     the vector layer is generalized.
   - Stated for any k ≤ k1 with 1 ≤ k1 and L = k1+2. Strict decrease at
     every level ≤ k1.
   - Hypotheses actually needed: positivity, `F' < F` (respectively
     `F < F'`), and for `ROS` that the redex reads `Sup f = box 1 ones Fv`.
     The numeral bound `Nv₀ < Ω^ω` is **not** needed for `RF`: the factor
     ω^{f₁} in `(f n)₀` is absorbed by the gap at level 1.
   - Original plan, kept for the record:
   - These can be checked before any notation exists: state them over Ord
     with an abstract base `e(x) = ω^{Ωs⊗x}` and natural arithmetic.
   - **First step of 3b: prove these two semantically.** If they fail,
     return to the user before building the notation layer.
2. **ε-ness of `cμ`.** `BN_eps` assumes `BS_nf`, which is what Gen
   establishes. We need a version that assumes only the shape of the
   index, or a reordering of the argument.
3. **Index reflection with `Ωs = BHO1`.** Routine but long, comparable to
   `CantorProduct.v` for VForms.
4. **Deviation from Howard.**
   - `Rf` is a new constant (O1) and `lev O = 1` (O3). Howard's system may
     avoid one or both.
   - Compare against the paper when it arrives.

### Changes to milestones 1–2 if approved

- `SystemTO.v`:
  - add `RFc` (typing, the step `st_RF`), and change `st_ROS` to the
    contractum `b f (Rf f a b)`;
  - drop `rof`/`star_rof`;
  - add values `v_RF`…`v_RF3`; extend `cd`, `app_view` and the `par`
    lemmas.
- `SystemTOModel.v`: add `cst (RFc C)`, and two `den_step` cases.
- `deltat` is unaffected (its step function ignores the recursive
  argument).

## Milestone 6 design: term heights reach BHO

`BachmannHoward = bphi powOmega bεΩ1 0`, and `bεΩ1` is the node with the
small children `btower n`. Unfolding `cfe`, BachmannHoward is the supremum
of `(c1 p)^k(0)` over finite compositions `p` of the `φ_{btower n}`. So it
suffices to find, for each n, a closed `Φ_n : O → O` with

    Maj Φ G  :=  ∀ closed u : O,  G (term_height u) ≤ term_height (Φ u)

for `G = bphi powOmega (btower n)`: compositions of finitely many `Φ_n`,
iterated k times, are closed terms of type O above `(c1 p)^k(0)`.

Everything is stated on closed terms and reductions (`star`,
`term_height_star`, `term_height_Sup`), never on equality of semantic
functions, so no function extensionality is needed. Recursion on a tree
argument is proved by well-founded induction on `μ`, as in `R_indO`.

### 6a. Common fixpoints (`cfe`) in T_O

`bphi f (bnode A g C h) = cfe f (A + C) F` with components
`F (inl a) = bphi f (g a)` and `F (inr c) = ξ ↦ bphi f (h c ξ) 0`.
Given `Φf` with `Maj Φf f` and a family `Fam : N → (O → O)` that covers
every component (for each k some `Fam n` majorizes `F k`), the term

    J u      = Sup (0 ↦ u ; n+1 ↦ Fam n u)
    H_k x    = J^k (Φf' x),   Φf' x = Sup (0 ↦ x ; _ ↦ Φf x)
    E u      = R^O u (Body ZO ZO) (λ g r. Body (Sup g) (Sup r))
    Body x s = Sup (0 ↦ Φf' x ; k+1 ↦ (H_k)^k s)

majorizes `cfe f (A + C) F`. Uncovered family members are junk and cost
nothing. Only monotonicity of the semantic components is used (from
`bfam` and `bphi_mono_index`), and inflationarity comes from the `0 ↦ u`
branches, so no completeness of tree heights is needed.

### 6b. Index trees as codes

A node is read through its children only. For a T_O type R, write
`Fam R = (N → R) × (N → O → R)` (small children; Ω-families, at tree
arguments), `Alg R = Fam R → R` and `KC R = Alg R → Fam R`. A code
`κ : KC R` represents a tree T when, for every relation
`ρ ⊆ term × BOrd` closed under reduction and every algebra `a` that
respects ρ (children covered ⇒ node related), `κ a` covers the children
of T. Folding is `a (κ a)`.

- Evaluation: R₀ = O → O, ρ₀(v, T) = `bfam T → Maj v (bphi powOmega T)`,
  and the algebra is 6a's `cfe` term.
- `badd M P`: `κ (a) = κ_M a ∪ κ_P (a_M)` with `a_M fam = a (κ_M a ∪ fam)`.
  The proof instantiates the representation of P at `ρ_M(r, T) =
  ρ(r, badd M T)`, which is why codes quantify over ρ.
- `embed`, `bmul P (embed ξ)`, `bmul P bOmega`, `bOmega`, `bsucc`,
  `bzero`, `blub`: by recursion on tree arguments (`R^O`) at type `KC R`.
- `bexpΩ`: folding the code of y at level `KC R` with the bexpΩ algebra
  gives the code of `bexpΩ y` at level R. With R₀ = O → O and
  R_{k+1} = KC R_k, `btower n` at R₀ comes from `bsucc bOmega` at R_n by n
  applications. This is the type-level raising: one level per exponential.
- Unions of families use interleaving and a diagonal enumeration of
  pairs, defined with the N-recursor.

### 6c. Steps and checkpoints

1. **DONE** (`Analysis/HowardLowerKit.v`): closed λ-terms (`Lam`, `beta`,
   `fvb`, `typing_inst`), `O_ind` (induction on closed tree terms via μ),
   `Maj`, `caseN`/`iterN`, tree addition, `MULWF` (x·ω), and
   `Maj_EXPW : Maj EXPW powOmega`. (Unions of families are still to come,
   with the codes.)
2. **DONE** (`Analysis/HowardLowerCFE.v`, `Analysis/HowardLowerVeblen.v`):
   `Maj_CFE`, where the family is an argument of the closed term `CFE`.
   Checkpoint: `Maj_VEB` (φ at `embed (height t)`), `Maj_Omega`, and
   `bphi_Omega_lt_Hts : φ_Ω(0) < Hts`, i.e. Γ₀ < Hts. All axiom-free.
   - Pitfall: never let conversion push a substitution into a closed
     constant (it expands the bracket abstraction, which took minutes);
     rewrite with `typing_closed`. Avoid `repeat econstructor` on typing
     goals with unknown argument types.
3. Codes and closure under the tree operations (6b). Refined design:
   - Relations ρ ⊆ term × BOrd are required to be closed backward under
     `star` (with typing) and **downward under `bsub`**:
     `ρ r T → bsub T' T → ρ r T'`. Then `rep` is also downward closed, which
     absorbs the gap `height (Sup g) ≈ ord nat (height ∘ g)` (only `≈`,
     since `term_height` does not compute), via `bsub_embed`,
     `bsub_badd_r`, `bsub_bmul_r` and `bsub_bexpΩ`.
   - Base relation: `ρ₀ r T := ∀ T', bsub T' T → bfam T' → Maj r (bphi
     powOmega T')`. Its algebra (`CFE` on the union of the small family and
     the diagonals `u ↦ B n u 0` of the big family) respects ρ₀: kids of
     `T' ⊑ T` are `⊑` kids of T, and `bfam T'` gives monotone components.
   - covers ρ fam T: each small kid of T has some `n` with
     `ρ (π₁ fam n) kid`; each Ω-family `c` has some `n` with
     `∀ closed u : O, ρ (π₂ fam n u) (bbigSz T c (term_height u))`.
   - Family unions: the N-recursor enumerates pairs along diagonals,
     `UNION : (N → N → X) → N → X`; binary unions go through a two-element
     family. Composition `S (K g) f` and pairing `Pc a` avoid binders inside
     open terms.
   - Operations: zero, lub (union), node, sup, succ, add (`κ_M a ∪
     κ_P (a_M)`), `bmul P (embed t)` (by R^O on t, at type KC R), `bmul P Ω`,
     Ω, and the bexpΩ algebra at level `KC R`.
4. `btower n` at level n, `height_cofinal`, `Hts ≈ BachmannHoward`.

**Steps 3–4 DONE (2026-11-24), axiom-free.**
- `Analysis/HowardLowerFam.v`: `COMP`, the diagonal enumeration of pairs
  (`enum_onto`), `UNION`/`UNION2` with hit lemmas.
- `Analysis/HowardLowerCodes.v`: `rep`, `good`, `covers`; codes and
  representation lemmas `rep_empty`, `rep_node`, `rep_lub`, `rep_sup`,
  `rep_succ`, `rep_add`, `rep_emb`, `rep_Omega`, `rep_mule`, `rep_mulO`,
  `rep_exp` (the bexpΩ algebra at level `KC R`); `lvl`, `tcode`,
  `rep_tcode m k : rep (lvl k) (tcode m k) (btower m)`.
- `Analysis/HowardLower.v`: the evaluation algebra `ALG0` (`CFE` on the
  small family united with the diagonals of the big family) respects ρ₀;
  `Maj_tower m : Maj (PHIT m) (φ_{btower m})`;
  `BachmannHoward_le_Hts`, **`Hts_BachmannHoward : Hts ≈ BachmannHoward`**,
  and `height_cofinal : α < BHO → ∃ closed M : O, α ≤ term_height M`.

## Comparison with Howard 1972 (read 2026-11-28)

**Howard's systems.**
- **U** (§1): sorts N and W (trees). Function constants for primitive
  recursion and transfinite recursion (1.4)–(1.5); `J : N → W` embeds
  numbers as *distinct minimal* trees, `ρ : W → N` (0 iff nonminimal,
  `ρ(Ju) = u+1`), `δ : W N W` (immediate predecessors). Atoms: equations
  of sort N. Axioms: transfinite induction (1.3), and "ω upper bounds"
  (1.2) `∀u∃X D(u,X) → ∃Z∀u[ρZ = 0 ∧ D(u, Z_u)]` (choice N→W, then Σ).
  §1f–h: positive inductive definitions, in particular the
  accessibility predicate, are derivable in U.
- **V** (§2a): free-variable theory of functionals of finite type over N
  and W; prime formulas are equations at **all** types with equality
  axioms; constants I, K, S, pairing, R, J, Σ, ρ, δ, and the transfinite
  recursor Φ with `Φ(Σf)HG = Hf(λn.Φ(fn)HG)`.
- **V\*** (§2b): quantifiers of all types over V, prime formulas
  equations at type N, plus the characterization axioms `C ↔ C_D`.
  U ⊆ V\*, via the Gödel (Dialectica) interpretation.

**Howard's results.**
- Thm 3.4: every closed term of type W of V has size < Δ, where
  Δ = Bachmann's φ_c(1), c = ε_{Ω+1}. Method: Tait's infinite terms with an
  index ranging over W (§3a), lengths built from natural sums/products,
  exp and Gerber's θ (§3c), and a cut-elimination-like transformation
  (Thms 3.1–3.3). No strong normalization is proved; computability of V
  comes from Zucker.
- Thms 4.1–4.3: Δ is the least ordinal above the sizes of decidable
  relations whose transfinite induction is provable in H + P
  (accessibility predicate), equivalently in U or V\*. The upper bound is
  Gödel interpretation + Thm 3.4. The lower bound cites Gerber's
  well-ordering proof.
- Thm 4.4: Δ is the least upper bound of the sizes of closed terms of
  type W of V (from 3.4, 4.1, 4.3).

**Ours, side by side.**
- T_O ≈ V. We use one minimal object `0_O` instead of `J u` for every
  u, and reduction semantics instead of equations at all types; `ρ` and
  `δ` are definable. Our `R^O` has Φ's equations; `Rf` is a technical
  device of our assignment. `Jt` is *not* Howard's J (docs fixed).
- Size vs height: Howard's size = 1 + our height. The suprema coincide,
  since BHO is a limit.
- Δ = φ_c(1) in Bachmann's/Gerber's numbering; ours is
  `bphi powOmega bεΩ1 0`, certified against our formalization of
  Bachmann's φ (`BachmannAgree.bach_BachmannHoward`). The identification
  of the notations is the standard calibration; it is not formalized.
- Milestone 3 (`height_below_BHO`) ↔ Thm 3.4, by a different method: a
  Howard-1970-style vector assignment that decreases under every
  reduction step. This gives **strong normalization** as well, which
  Howard does not prove. Docs that called it "Howard's assignment" were
  corrected.
- Milestone 6 (`Hts_BachmannHoward`) ↔ Thm 4.4, but the lower half is
  proved **directly** (Church-coded index trees, CFE terms). Howard goes
  through provable transfinite induction (Thm 4.3) and Gerber.
- HAO ↔ between U and V\*: all finite types and choice in all types, as
  in V\*, but without the full scheme `C ↔ C_D`. `HAO_Ex_O_witness` ↔
  Thm 4.1's use of the Gödel interpretation (a proof of ∃X yields a closed
  W-term) + Thm 3.4.
- **Howard's Thm 4.2, upper half: DONE (2026-11-28), constructively**
  (`Analysis/HAOTI.v`). The order type is replaced by an inductive rank
  bound `Rk u α`; "|≺| < BHO" becomes `∃α < BHO ∀u Rk u α`.
  - (a) `HAO_acc_bound`: if HAO ⊢ ∀u ∃X^O ∀m (FB X m u = 0) (tree
    certificates of accessibility, §1g; FB by R^O, with the pair
    enumeration), then all ranks lie below some α < BHO.
  - (b) `HAO_TI_bound` / `HAO_TI_scheme_bound`: the same if HAO proves
    transfinite induction along ≺ (at the instance Acc). `prog_acc` is a
    formal HAO derivation of progressiveness of Acc (`HAODerived.v`:
    equality rules and number cases).
  - It needed **open conversion** `p_oconv` (`ostep`/`ostar`): the
    recursion equations at symbolic arguments (`R (S t)`, `Rf … n`), which
    T_O reduction only fires on numerals. These are Howard's equation axioms
    (2.12), (2.20). Sound because closed instances are joinable
    (`ostep_join`, `ostar_value`).
- **Not covered (deferred, user decision 2026-11-28):** the lower half
  (Thm 4.3: TI provable for every α < BHO).
  - Route 1, faithful: Gerber's/Buchholz's well-ordering proof inside HAO,
    with the notation system coded in T_O. Estimated 8–15k lines plus
    2–4k of infrastructure.
  - Route 2, cheap: the subtree relations of the closed trees from
    milestone 6 (decidable relations on node codes), with TI proved by
    O-induction; combined with `height_cofinal` it gives the
    characterization of Thm 4.3. Estimated 1.5–3k lines; the bulk is an
    arithmetic library inside HAO (pairing and its inverses for variable
    arguments), since HAO has no tree equality and is intensional
    (choice-sequence addresses don't work for extraction).
