import GarrenBoozer.NearAxis.ClosureCoefficients

namespace GarrenBoozer.NearAxis

open MvPolynomial

private noncomputable def diskExponent (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i+Finsupp.single 1 j

private theorem diskExponent_zero (i j : ℕ) : diskExponent i j 0 = i := by simp [diskExponent]
private theorem diskExponent_one (i j : ℕ) : diskExponent i j 1 = j := by simp [diskExponent]

private theorem diskExponent_components (a : Fin 2 →₀ ℕ) : diskExponent (a 0) (a 1) = a := by
  ext j
  fin_cases j <;> simp [diskExponent_zero,diskExponent_one]

/-- Compute a product coefficient using a finite rectangular
convolution. Only the requested input coefficients are used. -/
theorem transverseCoefficient_mul {K : Type*} [CommSemiring K]
    (p q : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (p*q) i j =
      ∑ r ∈ Finset.range (i+1) ×ˢ Finset.range (j+1),
        transverseCoefficient p r.1 r.2 * transverseCoefficient q (i-r.1) (j-r.2) := by
  classical
  change (p*q).coeff (diskExponent i j) = _
  rw [coeff_mul]
  have hs {d : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)}
      (hd : d ∈ Finset.antidiagonal (diskExponent i j)) :
      d.1 0+d.2 0 = i ∧ d.1 1+d.2 1 = j := by
    have he := Finset.mem_antidiagonal.mp hd
    exact ⟨by simpa [diskExponent_zero] using congrArg (fun z : Fin 2 →₀ ℕ => z 0) he,
      by simpa [diskExponent_one] using congrArg (fun z : Fin 2 →₀ ℕ => z 1) he⟩
  apply Finset.sum_bij (fun d _ => (d.1 0,d.1 1))
  · intro d hd
    obtain ⟨h₀,h₁⟩ := hs hd
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  · intro d hd e he h
    obtain ⟨hd₀,hd₁⟩ := hs hd
    obtain ⟨he₀,he₁⟩ := hs he
    have h₀ : d.1 0 = e.1 0 := congrArg Prod.fst h
    have h₁ : d.1 1 = e.1 1 := congrArg Prod.snd h
    refine Prod.ext ?_ ?_
    · rw [← diskExponent_components d.1, ← diskExponent_components e.1, h₀,h₁]
    · have h₂ : d.2 0 = e.2 0 := by omega
      have h₃ : d.2 1 = e.2 1 := by omega
      rw [← diskExponent_components d.2, ← diskExponent_components e.2,h₂,h₃]
  · intro r hr
    obtain ⟨h₀,h₁⟩ := Finset.mem_product.mp hr
    have hi := Finset.mem_range.mp h₀
    have hj := Finset.mem_range.mp h₁
    refine ⟨(diskExponent r.1 r.2,diskExponent (i-r.1) (j-r.2)), ?_, ?_⟩
    · apply Finset.mem_antidiagonal.mpr
      ext k
      fin_cases k
      · change diskExponent r.1 r.2 0 + diskExponent (i-r.1) (j-r.2) 0 = diskExponent i j 0
        simp only [diskExponent_zero]
        omega
      · change diskExponent r.1 r.2 1 + diskExponent (i-r.1) (j-r.2) 1 = diskExponent i j 1
        simp only [diskExponent_one]
        omega
    · exact Prod.ext (diskExponent_zero ..) (diskExponent_one ..)
  · intro d hd
    obtain ⟨h₀,h₁⟩ := hs hd
    have he₀ : i-d.1 0 = d.2 0 := by omega
    have he₁ : j-d.1 1 = d.2 1 := by omega
    change p.coeff d.1*q.coeff d.2 =
      p.coeff (diskExponent (d.1 0) (d.1 1)) * q.coeff (diskExponent (i-d.1 0) (j-d.1 1))
    rw [he₀,he₁,diskExponent_components,diskExponent_components]

@[simp] theorem transverseCoefficient_pderiv_zero {K : Type*} [CommSemiring K]
    (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (pderiv 0 p) i j = transverseCoefficient p (i+1) j*(i+1 : ℕ) := by
  change (pderiv 0 p).coeff (diskExponent i j) = _
  rw [coeff_pderiv,diskExponent_zero]
  have he : diskExponent i j + Finsupp.single 0 1 = diskExponent (i+1) j := by
    ext k
    fin_cases k <;> simp [diskExponent_zero,diskExponent_one]
  rw [he]
  push_cast
  rfl

@[simp] theorem transverseCoefficient_pderiv_one {K : Type*} [CommSemiring K]
    (p : DiskPolynomial K) (i j : ℕ) :
    transverseCoefficient (pderiv 1 p) i j = transverseCoefficient p i (j+1)*(j+1 : ℕ) := by
  change (pderiv 1 p).coeff (diskExponent i j) = _
  rw [coeff_pderiv,diskExponent_one]
  have he : diskExponent i j + Finsupp.single 1 1 = diskExponent i (j+1) := by
    ext k
    fin_cases k <;> simp [diskExponent_zero,diskExponent_one]
  rw [he]
  push_cast
  rfl

end GarrenBoozer.NearAxis
