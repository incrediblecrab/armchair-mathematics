{
  "direction": "P",
  "overview": "This blueprint gives the witness k = 5; it is not a compiled proof. The key is to bound two costs separately. Multilinear expansion leaves at most s = (a−1)² exceptional columns, with every other column constant and drawn from a palette of D = a(a−1)+1 vectors. A polynomial identity absorbs the exceptional columns if one palette vector occurs in at least (a−1)s constant columns. Pigeonholing costs only s + D(a−1)s ≤ a⁵ columns in total.",
  "lemmas": [
    {
      "name": "row_evaluation",
      "lean_statement": "theorem row_evaluation (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :\n    ∃ E : SymPow a (SymPow b V) →ₗ[ℂ] ((Fin a → (V →ₗ[ℂ] ℂ)) → ℂ),\n      Function.Injective E ∧\n      ∀ (w : Fin a → Fin b → V) (f : Fin a → (V →ₗ[ℂ] ℂ)),\n        E (symMonomial a (SymPow b V) (fun i => symMonomial b V (w i))) f =\n          (a.factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin a),\n            ∏ i : Fin a, ∏ j : Fin b, f i (w (τ i) j)",
      "informal_proof": "Choose a basis of V and identify its symmetric algebra with the polynomial algebra on that basis. The degree-b basis monomials form a basis of the specified span: expand each product by multilinearity for one inclusion, and write each basis monomial as a product for the other. Thus an outer monomial basis is indexed by multisets of a degree-b basis monomials. Send each such multiset to the average of all its row orderings, evaluated at f. Distinct multisets have disjoint polynomial supports, and each ordering has nonzero coefficient. Evaluation preserves independence because the basis coordinates of the f i vary freely over the infinite field ℂ. Multilinear expansion gives the displayed formula for arbitrary w.",
      "hardest": false
    },
    {
      "name": "canonical_exists_unique",
      "lean_statement": "theorem canonical_exists_unique (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :\n    ∃! μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V),\n      IsCanonicalMap a b V μ",
      "informal_proof": "For u in SymPow a V, form the function qᵤ(f) by polarizing evaluation of u: sum its evaluations at ∑ i∈T, f i over all subsets T, with coefficient (−1)^(a−|T|)/a!. This is linear in u; on a pure product it is the average over assignments of its a factors to the a rows. Extend u ↦ qᵤ by SymmetricAlgebra.lift into the algebra of functions and restrict to outer degree b. On a nested generating monomial the result is the product of its b column averages. By row_evaluation this equals E of canonicalFormula: the extra row permutation in E is absorbed by reindexing every column permutation. Nested generating monomials span by the two span definitions and multilinearity. Hence the restricted map lands in the range of E, and inverting E on its range gives μ. The same spanning argument gives uniqueness.",
      "hardest": false
    },
    {
      "name": "shared_columns_mem_range",
      "lean_statement": "theorem shared_columns_mem_range (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]\n    (ha : 2 ≤ a) (μ : SymPow b (SymPow a V) →ₗ[ℂ] SymPow a (SymPow b V))\n    (hμ : IsCanonicalMap a b V μ) (w : Fin a → Fin b → V)\n    (S C : Finset (Fin b)) (x : V) (hd : Disjoint S C)\n    (hc : ∀ j : Fin b, j ∉ S → ∀ i i' : Fin a, w i j = w i' j)\n    (hx : ∀ j ∈ C, ∀ i : Fin a, w i j = x)\n    (hn : (a - 1) * S.card ≤ C.card) :\n    symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∈ LinearMap.range μ",
      "informal_proof": "Work under the injective E. A product of b single-column averages is in E(range μ) by hμ. Put s = |S|, use independent variables Xᵢ for fᵢ(x) and Yᵢₗ for fᵢ(vₗ), where l labels the entries of the exceptional columns, and write H = ∏ᵢ Xᵢ. In the localization at H, put Zᵢₗ = Yᵢₗ/Xᵢ. The exceptional row average is HˢF(Z), where F is a row-orbit average of total degree as. Express F as a sum of products of at most as elementary symmetric polynomials eₖ(L(Z₁),…,L(Zₐ)), with L a linear form. Explicitly, inclusion-exclusion on collisions of row indices expresses the orbit sum as products of traces ∑ᵢ m(Zᵢ) of monomials. Polarization writes a degree-d monomial as a linear combination of d-th powers of linear forms; Newton identities then express each power trace in the eₖ, preserving weight d when eₖ has weight k. Thus the number of positive-weight factors is at most as. Now H times each eₖ is binom(a,k) times the column average with k copies of the vector specified by L and a−k copies of x; H itself is the all-x column. Consequently H^(as)F is a sum of products of exactly as column averages, padding each term with H. This is a polynomial identity before evaluation, since localization of the polynomial ring at H is injective; it remains valid even when some fᵢ(x) vanish. It handles S together with (a−1)s columns from C. Every remaining column is constant and supplies one more column average, giving exactly b factors.",
      "hardest": true
    },
    {
      "name": "row_powers_span",
      "lean_statement": "theorem row_powers_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V] :\n    Submodule.span ℂ (Set.range (fun y : Fin a → V =>\n      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)))) = ⊤",
      "informal_proof": "The alternating subset sum of (∑ j∈T, v j)^b is b! times the product of the b vectors: inclusion-exclusion leaves just the terms using every index. Thus pure b-th powers span SymPow b V, including b = 0 by the empty product convention. Expand each factor of an outer generating monomial in this span.",
      "hardest": false
    },
    {
      "name": "bounded_core_span",
      "lean_statement": "theorem bounded_core_span (a b : ℕ) (V : Type u) [AddCommGroup V] [Module ℂ V]\n    (ha : 2 ≤ a) (y : Fin a → V) :\n    ∃ L : Fin (a * (a - 1) + 1) → V,\n      symMonomial a (SymPow b V) (fun i => symMonomial b V (fun _ => y i)) ∈\n        Submodule.span ℂ {z : SymPow a (SymPow b V) |\n          ∃ (w : Fin a → Fin b → V) (S : Finset (Fin b)),\n            z = symMonomial a (SymPow b V) (fun i => symMonomial b V (w i)) ∧\n            S.card ≤ (a - 1) ^ 2 ∧\n            ∀ j : Fin b, j ∉ S →\n              ∃ t : Fin (a * (a - 1) + 1), ∀ i : Fin a, w i j = L t}",
      "informal_proof": "Set D = a(a−1)+1 and s = (a−1)². Take Lₜ = ∑ᵢ tⁱ yᵢ using the D distinct integer scalars t. Any a labels span all yᵢ by Vandermonde inversion, without requiring the yᵢ to be independent. Induct on the number r of unprocessed columns, allowing arbitrary entries in span(y) there and keeping already extracted columns fixed. If r > s, take m = s+1 unprocessed factors in each row. Expand these one at a time in palette vectors not yet chosen in that row: at least D−(m−1) = a labels are available at every choice. In each resulting term each row uses m distinct labels, missing only D−m = a−1. All a rows together miss at most a(a−1) < D labels in the union of their missing sets. A label used in every row can therefore be moved, by commutativity within each row, into one common column. Mark it extracted and recurse on r−1. At r ≤ s take the unprocessed positions as S. Linearity in every entry makes each expansion a span containment.",
      "hardest": false
    },
    {
      "name": "answer_P",
      "lean_statement": "theorem answer_P : P.{u}",
      "informal_proof": "Take k = 5 and obtain μ and uniqueness from canonical_exists_unique. By row_powers_span it suffices to put every row-power generator in μ.range. Apply bounded_core_span and Submodule.span_le. For each spanning array choose its palette label at every position outside S. With s = (a−1)² and D = a(a−1)+1, one has s + D(a−1)s ≤ a⁵: use s ≤ a², D ≤ a², and 1 + a²(a−1) ≤ a³. Hence b−|S| ≥ D(a−1)s. Some label has a fiber C of size at least (a−1)s ≥ (a−1)|S|. Apply shared_columns_mem_range with that fiber and its palette vector. This gives μ.range = ⊤, hence surjectivity.",
      "hardest": false
    }
  ]
}
