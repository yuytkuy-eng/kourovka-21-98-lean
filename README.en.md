# A Lean 4 proof of Kourovka 21.98

[中文](README.md) · **English**

M. Morigi asks in [The Kourovka Notebook, v46, page 181](https://arxiv.org/pdf/1401.0300v46#page=181) whether a finite cover of the values of a multilinear commutator word $w$ by cyclic subgroups of a group $G$ forces its verbal subgroup $w(G)$ to be finite-by-cyclic.

**Yes.** There is a finite normal subgroup $N \trianglelefteq w(G)$ such that $w(G)/N$ is cyclic. The quotient may be trivial. The proof works for arbitrary groups, including infinitely generated groups.

## Formal statement

The theorem `K2198.morigi` in [Kourovka.lean](Kourovka.lean) takes the family of cyclic subgroups as an argument.

```lean
theorem morigi (G : Type u) [Group G] (w : Word) (C : Set (Subgroup G))
    (fin : C.Finite) (cyc : ∀ H ∈ C, IsCyclic H)
    (cover : ∀ x : Idx w → G, ∃ H ∈ C, ev w x ∈ H) :
    ∃ N : Subgroup (verbal G w), ∃ _ : N.Normal, Finite N ∧ IsCyclic (verbal G w ⧸ N)
```

[Tree.lean](Kourovka/Tree.lean) represents a word by an ordered binary tree. A leaf `Word.var` stands for one variable. A node `Word.br l r` denotes $[l,r]$, using the convention $[a,b]=a^{-1}b^{-1}ab$. The leaf indices of the two children form a disjoint sum. Every leaf can be assigned a group element independently, even if the two subtrees have identical shapes. Renaming variables leaves the set of values unchanged.

The set `values G w` is the range of evaluation. Its generated subgroup is `verbal G w`. The theorem `K2198.kourovka_21_98` encodes the cover using integer powers of finitely many generators. The theorem `K2198.morigi` converts the given family of cyclic subgroups to this form.

## Verification

The project pins Lean 4.19.0 and mathlib v4.19.0. With elan installed, run these commands at the repository root. The first run requires network access to fetch missing dependencies.

```sh
lake exe cache get
lake build
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) asks the Lean kernel to replay the mathematical declarations in an environment initialized only with external dependencies. It follows Lean's replay convention for excluding compiler-generated execution helpers. It checks for both theorems and permits only the axioms `propext`, `Classical.choice`, and `Quot.sound`. The local run replayed 370 declarations in 23 modules and excluded 59 compiler helpers. Run `lake env lean Kourovka.lean` to display the two `#print axioms` reports separately.

## Proof outline

The cover constrains individual word values. In general, a set can lie in a union of two lines while generating a group of rank two. The two standard basis vectors of the integer lattice illustrate the obstruction. Step 3 uses the structure of multilinear commutator words to rule it out here.

1. [Orbit](Kourovka/Orbit.lean) compares integer exponents under repeated conjugation and proves that each word value has a finite conjugacy class. [FiniteDerived](Kourovka/FiniteDerived.lean) proves finite generation of $W=w(G)$. The conjugation action on a finite generating set yields only finitely many possible commutators. Schur's theorem gives finiteness of $W'$.
2. [Kourovka](Kourovka.lean) proves that $W$ contains a term of the derived series of $G$. Passing to $G/W'$ makes the ambient group solvable and its verbal subgroup abelian.
3. The theorem `solveH` in [SolvableLines](Kourovka/SolvableLines.lean) treats solvable groups. If a homomorphism into the rational plane sends word values into a finite union of lines through the origin, the image of the generated subgroup lies in one of those lines. The proof uses [simultaneous choices of inputs](Kourovka/Simultaneous.lean), [finite differences](Kourovka/Paths.lean), [induction on derived depths](Kourovka/Depth.lean), and [crossed homomorphisms](Kourovka/Cocycle.lean).
4. [Bridge](Kourovka/Bridge.lean) turns a cyclic cover into a line cover. [TorsionFreePart](Kourovka/TorsionFreePart.lean) and [RankOne](Kourovka/RankOne.lean) remove the finite torsion subgroup. If two independent basis vectors remain, projection onto their two coordinates contradicts step 3. The free part therefore has rank at most one. [Pullback](Kourovka/Pullback.lean) lifts the conclusion to $W$.

Lean verifies the formal statement above. The correspondence between that statement and the published question merits independent review. This repository makes no claim of publication priority.
