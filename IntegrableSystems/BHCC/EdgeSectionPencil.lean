module

public import IntegrableSystems.BHCC.BilinearPencil
public import IntegrableSystems.BHCC.PotentialRank

/-!
# Edge-section pencils from finite minor conditions

The section criterion uses only fixed-size field tuples. Its pencil has bilinear generators,
including a nonzero first generator suitable for a rational-potential denominator.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial BilinearRank

variable {K : Type*} [Field K]

/-- All four maximal coefficient minors vanish for every triple of sections at this edge. -/
def EdgeSectionMinorsZero (P : MvPolynomial (Vertex 4) K) (d : Fin 4) (w : Vertex 3) : Prop :=
  ∀ f : Fin 3 → Vertex 4 → K, let c := fun i ↦ edgeCoeffs d w P (f i)
    coefficientMinor c 1 2 3 = 0 ∧ coefficientMinor c 0 1 3 = 0 ∧
      coefficientMinor c 0 2 3 = 0 ∧ coefficientMinor c 0 1 2 = 0

/-- A bilinear pencil contains every edge section and has a nonzero denominator generator. -/
def EdgeSectionPencil (P : MvPolynomial (Vertex 4) K) (d : Fin 4) (w : Vertex 3)
    (u v : Fin 4 → K) : Prop :=
  u ≠ 0 ∧ ∀ f : Vertex 4 → K, ∃ α β : K,
    edgeRestrict d w f P = C α * bilinearPoly u + C β * bilinearPoly v

/-- A nonzero edge-bilinear equation has at least one nonzero section coefficient row. -/
theorem exists_edgeCoeffs_ne_zero [Infinite K] (d : Fin 4) (w : Vertex 3)
    {P : MvPolynomial (Vertex 4) K} (hP : P ≠ 0)
    (h0 : P.degreeOf (Fin.insertNth d false w) ≤ 1)
    (h1 : P.degreeOf (Fin.insertNth d true w) ≤ 1) :
    ∃ f : Vertex 4 → K, edgeCoeffs d w P f ≠ 0 := by
  by_contra! h
  apply hP
  refine MvPolynomial.funext fun f ↦ ?_
  simpa [replaceEdge_self, h f, bil] using
    (edgeBilinear_eval d w P h0 h1).1 f (edgePair d w f)

/-- The finite section-minor condition supplies a bilinear pencil containing every section. -/
theorem exists_edgeSectionPencil_of_minors [Infinite K] (d : Fin 4) (w : Vertex 3)
    {P : MvPolynomial (Vertex 4) K} (hP : P ≠ 0)
    (h0 : P.degreeOf (Fin.insertNth d false w) ≤ 1)
    (h1 : P.degreeOf (Fin.insertNth d true w) ≤ 1) (hm : EdgeSectionMinorsZero P d w) :
    ∃ u v : Fin 4 → K, EdgeSectionPencil P d w u v := by
  have hall (s t r : Vertex 4 → K) (a b j : Fin 4) :
      coefficientMinor ![edgeCoeffs d w P s, edgeCoeffs d w P t, edgeCoeffs d w P r] a b j = 0 := by
    obtain ⟨h123, h013, h023, h012⟩ := hm ![s, t, r]
    simpa [coefficientMinor, Matrix.det_fin_three] using
      coefficientMinor_eq_zero_of_four _ h123 h013 h023 h012 a b j
  obtain ⟨u, v, hu, hspan⟩ := exists_pair_spanning_of_minors (edgeCoeffs d w P)
    (exists_edgeCoeffs_ne_zero d w hP h0 h1) hall
  refine ⟨u, v, hu, fun f ↦ ?_⟩
  obtain ⟨α, β, hf⟩ := hspan f
  exact ⟨α, β, (edgeRestrict_eq_bilinearPoly d w P h0 h1 f).trans
    ((congrArg bilinearPoly hf).trans (bilinearPoly_smul_add_smul u v α β))⟩

/-- Within a fibre of the pencil quotient, replacing one edge preserves the zero set. -/
theorem EdgeSectionPencil.zero_iff_of_cross {P : MvPolynomial (Vertex 4) K}
    {d : Fin 4} {w : Vertex 3} {u v : Fin 4 → K}
    (h : EdgeSectionPencil P d w u v) (f : Vertex 4 → K) (p q : Fin 2 → K)
    (hp : eval p (bilinearPoly u) ≠ 0) (hq : eval q (bilinearPoly u) ≠ 0)
    (hc : eval p (bilinearPoly v) * eval q (bilinearPoly u) =
      eval q (bilinearPoly v) * eval p (bilinearPoly u)) :
    eval (replaceEdge d w f p) P = 0 ↔ eval (replaceEdge d w f q) P = 0 := by
  obtain ⟨α, β, hf⟩ := h.2 f
  have hscale :
      eval p (edgeRestrict d w f P) * eval q (bilinearPoly u) =
        eval q (edgeRestrict d w f P) * eval p (bilinearPoly u) := by
    rw [hf]
    simp only [map_add, map_mul, eval_C]
    linear_combination β * hc
  rw [← eval_edgeRestrict d w f P p, ← eval_edgeRestrict d w f P q,
    ← mul_eq_zero_iff_right hq, hscale, mul_eq_zero_iff_right hp]

omit [Field K] in
/-- Edge pairs in one direction determine every vertex value. -/
theorem eq_of_edgePair_eq (d : Fin 4) {f g : Vertex 4 → K}
    (h : ∀ w, edgePair d w f = edgePair d w g) : f = g := by
  funext v
  have hv := Fin.insertNth_self_removeNth d v
  cases hb : v d
  · simp only [hb] at hv
    simpa [edgePair, hv] using congrFun (h (Fin.removeNth d v)) 0
  · simp only [hb] at hv
    simpa [edgePair, hv] using congrFun (h (Fin.removeNth d v)) 1

/-- Replace the complete pairs on a finite set of disjoint parallel edges. -/
def mixEdges (d : Fin 4) (s : Finset (Vertex 3)) (f g : Vertex 4 → K) : Vertex 4 → K :=
  fun v ↦ if Fin.removeNth d v ∈ s then g v else f v

omit [Field K] in
/-- A mixed assignment selects the entire pair from exactly one of its inputs. -/
theorem edgePair_mixEdges (d : Fin 4) (s : Finset (Vertex 3)) (f g : Vertex 4 → K)
    (w : Vertex 3) :
    edgePair d w (mixEdges d s f g) = if w ∈ s then edgePair d w g else edgePair d w f := by
  funext j
  fin_cases j <;> by_cases hw : w ∈ s <;> simp [edgePair, mixEdges, hw]

omit [Field K] in
/-- Inserting an edge into the mixed set replaces precisely that pair. -/
theorem replaceEdge_mixEdges (d : Fin 4) (s : Finset (Vertex 3)) (f g : Vertex 4 → K)
    (w : Vertex 3) :
    replaceEdge d w (mixEdges d s f g) (edgePair d w g) = mixEdges d (insert w s) f g := by
  apply eq_of_edgePair_eq d
  intro t
  by_cases ht : t = w
  · subst t
    simp [edgePair_replaceEdge, edgePair_mixEdges]
  · rw [replaceEdge_other d ht]
    simp [edgePair_mixEdges, ht]

/-- The eight pencil quotients jointly saturate the equation off their denominators. -/
theorem zero_iff_of_edgeSectionPencils {P : MvPolynomial (Vertex 4) K} {d : Fin 4}
    {u v : Vertex 3 → Fin 4 → K} (h : ∀ w, EdgeSectionPencil P d w (u w) (v w))
    {f g : Vertex 4 → K}
    (hf : ∀ w, eval (edgePair d w f) (bilinearPoly (u w)) ≠ 0)
    (hg : ∀ w, eval (edgePair d w g) (bilinearPoly (u w)) ≠ 0)
    (hc : ∀ w, eval (edgePair d w f) (bilinearPoly (v w)) *
        eval (edgePair d w g) (bilinearPoly (u w)) =
      eval (edgePair d w g) (bilinearPoly (v w)) *
        eval (edgePair d w f) (bilinearPoly (u w))) :
    eval f P = 0 ↔ eval g P = 0 := by
  have hm (s : Finset (Vertex 3)) : eval (mixEdges d s f g) P = 0 ↔ eval f P = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      have he : mixEdges d ∅ f g = f := by funext v; simp [mixEdges]
      rw [he]
    | @insert w s hw ih =>
      rw [← replaceEdge_mixEdges]
      have hpair : edgePair d w (mixEdges d s f g) = edgePair d w f := by
        simp [edgePair_mixEdges, hw]
      have hz := (h w).zero_iff_of_cross (mixEdges d s f g) (edgePair d w f)
        (edgePair d w g) (hf w) (hg w) (hc w)
      rw [← hpair, replaceEdge_self] at hz
      exact hz.symm.trans ih
  have hu : mixEdges d Finset.univ f g = g := by funext v; simp [mixEdges]
  simpa only [hu] using (hm Finset.univ).symm

end IntegrableSystems.BHCC
