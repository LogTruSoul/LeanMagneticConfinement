import GarrenBoozer.Vacuum.FixedCoordinatePitch
import GarrenBoozer.Vacuum.BoozerLinePaths

open Filter Topology

namespace GarrenBoozer.Vacuum

open Geometry NearAxis Matrix

private theorem angularDirection_split (L : (Transverse × ℝ) →L[ℝ] ℝ)
    (v : Transverse) (ω ℓ : ℝ) :
    L (ω • v,ℓ) = ω * L (v,0) + ℓ * L (0,1) := by
  rw [show (ω • v,ℓ) = ω • (v,(0 : ℝ)) + ℓ • ((0 : Transverse),(1 : ℝ)) by simp,
    map_add,map_smul,map_smul]
  rfl

/-- Chain rule for the Euclidean cylindrical embedding after changing only
the angle in a chart. -/
theorem fderiv_geometricChart_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {chart : E × ℝ → Vec3 ℝ} {R Z angle : E × ℝ → ℝ} {p ξ : E × ℝ}
    (hC : DifferentiableAt ℝ chart p) (hA : DifferentiableAt ℝ angle p)
    (hR : DifferentiableAt ℝ R (p.1,angle p)) (hZ : DifferentiableAt ℝ Z (p.1,angle p))
    (hPosition : chart =ᶠ[𝓝 p] fun w => R (w.1,angle w) • circleRadial (angle w) +
      Z (w.1,angle w) • basisPhi) :
    let q := (p.1,angle p)
    let ℓ := fderiv ℝ angle p ξ
    let v := (ξ.1,ℓ)
    fderiv ℝ chart p ξ = R q • (ℓ • circleTangent (angle p)) +
      fderiv ℝ R q v • circleRadial (angle p) + fderiv ℝ Z q v • basisPhi := by
  let q := (p.1,angle p)
  let ℓ := fderiv ℝ angle p ξ
  let γ : ℝ → E × ℝ := fun s => p + s • ξ
  have hγ : HasDerivAt γ ξ 0 := by
    simpa [γ] using (((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add p)
  have hγ0 : γ 0 = p := by simp [γ]
  have ha := hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hf := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hPair : HasDerivAt (fun s => ((γ s).1,angle (γ s))) (ξ.1,ℓ) 0 := hf.prodMk ha
  have hPair0 : q = ((γ 0).1,angle (γ 0)) := by rw [hγ0]
  have hRad := hR.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPair hPair0
  have hVert := hZ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hPair hPair0
  have hAngVec : HasDerivAt (fun s => circleRadial (angle (γ s)))
      (ℓ • circleTangent (angle p)) 0 := by
    apply (hasDerivAt_circleRadial (angle p)).scomp_of_eq 0 ha
    simp [hγ0]
  have hChart := hC.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hChart' := ((hRad.smul hAngVec).add (hVert.smul_const (basisPhi : Vec3 ℝ)))
  simp only [Function.comp_apply,hγ0] at hChart'
  have hTendsto : Tendsto γ (𝓝 0) (𝓝 p) := by
    simpa only [hγ0] using hγ.continuousAt.tendsto
  exact hChart.unique (hChart'.congr_of_eventuallyEq (hTendsto.eventually hPosition))

/-- Changing the angular coordinate in the contravariant Boozer vector adds
the projected poloidal-pitch term to the derivative at fixed transverse
chart coordinates. The coefficient of the toroidal chart derivative is the
full angular derivative along the original Boozer direction. -/
theorem meridionalPitchProjection_of_contravariant
    {chart : Transverse × ℝ → Vec3 ℝ} {R Z angle : Transverse × ℝ → ℝ}
    {p : Transverse × ℝ} {v : Transverse} {ω T : ℝ} {B : Vec3 ℝ}
    (hC : DifferentiableAt ℝ chart p) (hA : DifferentiableAt ℝ angle p)
    (hR : DifferentiableAt ℝ R (p.1,angle p)) (hZ : DifferentiableAt ℝ Z (p.1,angle p))
    (hPosition : chart =ᶠ[𝓝 p] fun w => R (w.1,angle w) • circleRadial (angle w) +
      Z (w.1,angle w) • basisPhi)
    (hContra : fderiv ℝ chart p (ω • v,1) = T • B)
    (hAngular : fderiv ℝ angle p (ω • v,1) ≠ 0) :
    let q := (p.1,angle p)
    let ℓ := fderiv ℝ angle p (ω • v,1)
    (fderiv ℝ R q (0,1) + ω * (fderiv ℝ R q (v,0) / ℓ) = (T / ℓ) * (B ⬝ᵥ circleRadial (angle p))) ∧
    (fderiv ℝ Z q (0,1) + ω * (fderiv ℝ Z q (v,0) / ℓ) = (T / ℓ) * (B ⬝ᵥ basisPhi)) ∧
    R q * ℓ = T * (B ⬝ᵥ circleTangent (angle p)) := by
  let q := (p.1,angle p)
  let χ : Transverse × ℝ := (ω • v,1)
  let ℓ := fderiv ℝ angle p χ
  have hVector := (fderiv_geometricChart_coordinates hC hA hR hZ hPosition (ξ := χ)).symm.trans hContra
  have hr := congrArg (fun x : Vec3 ℝ => x ⬝ᵥ circleRadial (angle p)) hVector
  have hz := congrArg (fun x : Vec3 ℝ => x ⬝ᵥ (basisPhi : Vec3 ℝ)) hVector
  have hφ := congrArg (fun x : Vec3 ℝ => x ⬝ᵥ circleTangent (angle p)) hVector
  have hCircle : (circleRadial (angle p) ⬝ᵥ circleRadial (angle p)) = 1 := by
    simp [circleRadial,dotProduct,Fin.sum_univ_three]
    nlinarith [Real.sin_sq_add_cos_sq (angle p)]
  have hPerp : (circleTangent (angle p) ⬝ᵥ circleRadial (angle p)) = 0 := by
    simp [circleRadial,circleTangent,dotProduct,Fin.sum_univ_three]
    ring
  have hPerpZR : ((basisPhi : Vec3 ℝ) ⬝ᵥ circleRadial (angle p)) = 0 := by
    simp [circleRadial,basisPhi,dotProduct,Fin.sum_univ_three]
  have hPerpRZ : (circleRadial (angle p) ⬝ᵥ (basisPhi : Vec3 ℝ)) = 0 := by
    simp [circleRadial,basisPhi,dotProduct,Fin.sum_univ_three]
  have hPerpTZ : (circleTangent (angle p) ⬝ᵥ (basisPhi : Vec3 ℝ)) = 0 := by
    simp [circleTangent,basisPhi,dotProduct,Fin.sum_univ_three]
  have hVertNorm : ((basisPhi : Vec3 ℝ) ⬝ᵥ (basisPhi : Vec3 ℝ)) = 1 := by
    simp [basisPhi,dotProduct,Fin.sum_univ_three]
  have hTangentNorm : (circleTangent (angle p) ⬝ᵥ circleTangent (angle p)) = 1 := by
    simp [circleTangent,dotProduct,Fin.sum_univ_three]
    nlinarith [Real.sin_sq_add_cos_sq (angle p)]
  have hPerpRT : (circleRadial (angle p) ⬝ᵥ circleTangent (angle p)) = 0 := by
    rw [dotProduct_comm,hPerp]
  have hPerpZT : ((basisPhi : Vec3 ℝ) ⬝ᵥ circleTangent (angle p)) = 0 := by
    rw [dotProduct_comm,hPerpTZ]
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hCircle,hPerp,hPerpZR,mul_zero,
    mul_one,add_zero,zero_add] at hr
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hVertNorm,hPerpRZ,hPerpTZ,mul_zero,
    mul_one,add_zero,zero_add] at hz
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,hTangentNorm,hPerpRT,hPerpZT,mul_zero,
    mul_one,add_zero] at hφ
  have hSolve (L : (Transverse × ℝ) →L[ℝ] ℝ) (b : ℝ)
      (h : L (ω • v,ℓ) = T * b) :
      L (0,1) + ω * (L (v,0) / ℓ) = (T / ℓ) * b := by
    rw [angularDirection_split] at h
    field_simp [show ℓ ≠ 0 from hAngular]
    linarith
  exact ⟨hSolve (fderiv ℝ R q) _ hr,hSolve (fderiv ℝ Z q) _ hz,hφ⟩

/-- With vacuum Boozer period normalized to one, the angular derivative in
the reference toroidal field is one and the projected scale is `r²`. -/
theorem referenceToroidal_angularScale {r ℓ T Bφ : ℝ} (hr : r ≠ 0)
    (hProjection : r * ℓ = T * Bφ) (hReference : Bφ = r⁻¹) (hT : T = r^2) :
    ℓ = 1 ∧ T / ℓ = r^2 := by
  rw [hReference,hT] at hProjection
  have hℓ : ℓ = 1 := by
    apply mul_left_cancel₀ hr
    rw [hProjection,pow_two,mul_assoc,mul_inv_cancel₀ hr,mul_one]
  simp [hℓ,hT]

/-- In the normalized vacuum Boozer gauge, the differential of the
geometric angle equals the differential of the original toroidal label.
This calculation also applies to transverse label directions. -/
theorem angularDerivative_of_normalizedVacuumGauge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {chart : E × ℝ → Vec3 ℝ} {R Z angle : E × ℝ → ℝ} {p ξ : E × ℝ}
    (hC : DifferentiableAt ℝ chart p) (hA : DifferentiableAt ℝ angle p)
    (hR : DifferentiableAt ℝ R (p.1,angle p)) (hZ : DifferentiableAt ℝ Z (p.1,angle p))
    (hPosition : chart =ᶠ[𝓝 p] fun w => R (w.1,angle w) • circleRadial (angle w) +
      Z (w.1,angle w) • basisPhi)
    (hRadius : R (p.1,angle p) ≠ 0)
    (hGauge : fderiv ℝ chart p ξ ⬝ᵥ (R (p.1,angle p))⁻¹ • circleTangent (angle p) = ξ.2) :
    fderiv ℝ angle p ξ = ξ.2 := by
  let t := angle p
  let r := R (p.1,t)
  have hNorm : circleTangent t ⬝ᵥ circleTangent t = 1 := by
    simp [circleTangent,dotProduct,Fin.sum_univ_three]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hRad : circleRadial t ⬝ᵥ circleTangent t = 0 := by
    simp [circleRadial,circleTangent,dotProduct,Fin.sum_univ_three]
    ring
  have hVert : (basisPhi : Vec3 ℝ) ⬝ᵥ circleTangent t = 0 := by
    simp [circleTangent,basisPhi,dotProduct,Fin.sum_univ_three]
  let ℓ := fderiv ℝ angle p ξ
  have hDC : fderiv ℝ chart p ξ = r • (ℓ • circleTangent t) +
      fderiv ℝ R (p.1,t) (ξ.1,ℓ) • circleRadial t +
      fderiv ℝ Z (p.1,t) (ξ.1,ℓ) • basisPhi :=
    fderiv_geometricChart_coordinates hC hA hR hZ hPosition
  change fderiv ℝ chart p ξ ⬝ᵥ r⁻¹ • circleTangent t = ξ.2 at hGauge
  rw [hDC,dotProduct_smul] at hGauge
  simp only [add_dotProduct,smul_dotProduct,hNorm,hRad,hVert,smul_eq_mul,mul_one,mul_zero,
    add_zero] at hGauge
  have hr : r ≠ 0 := hRadius
  simpa only [← mul_assoc,inv_mul_cancel₀ hr,one_mul] using hGauge

end GarrenBoozer.Vacuum
