import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Moving a single distinguished direction in a finite derivative.
The first two slots are exchanged by the real second-derivative theorem.
The same exchange in the tail passes through one Fréchet derivative. -/

namespace GarrenBoozer.NearAxis

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}

private theorem head_two_directions {n : ℕ}
    (hf : ContDiffAt ℝ ((n : WithTop ℕ∞)+2) f x)
    (a b : E) (m : Fin n → E) :
    iteratedFDeriv ℝ (n+2) f x (Fin.cons a (Fin.cons b m)) =
      iteratedFDeriv ℝ (n+2) f x (Fin.cons b (Fin.cons a m)) := by
  let G := iteratedFDeriv ℝ n f
  have hG : ContDiffAt ℝ 2 G x := hf.iteratedFDeriv_right (by exact le_of_eq (add_comm 2 _))
  have hDif : DifferentiableAt ℝ (fderiv ℝ G) x :=
    (hG.fderiv_right (by norm_num : (1 : WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num)
  have horder : (1 : WithTop ℕ∞) + (↑(n+1) : WithTop ℕ∞) ≤ ↑n+2 := by
    push_cast
    rw [add_left_comm (1 : WithTop ℕ∞) (↑n)]
    norm_num
  have hform (u v : E) :
      iteratedFDeriv ℝ (n+2) f x (Fin.cons u (Fin.cons v m)) =
        (fderiv ℝ (fderiv ℝ G) x u v) m := by
    have hG₁ : ContDiffAt ℝ 1 (iteratedFDeriv ℝ (n+1) f) x :=
      hf.iteratedFDeriv_right horder
    rw [(hG₁.differentiableAt (by norm_num)).iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_cons]
    have he : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.cons v m)) =ᶠ[𝓝 x]
        (fun y => (fderiv ℝ G y v) m) := by
      refine Eventually.of_forall (fun y => ?_)
      change iteratedFDeriv ℝ (n+1) f y (Fin.cons v m) = (fderiv ℝ G y v) m
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    rw [he.fderiv_eq]
    have hu : DifferentiableAt ℝ (fun y => fderiv ℝ G y v) x :=
      hDif.clm_apply (differentiableAt_const v)
    rw [fderiv_continuousMultilinear_apply_const_apply hu, fderiv_clm_apply hDif
      (differentiableAt_const v)]
    simp
  rw [hform a b, hform b a, (hG.isSymmSndFDerivAt (by simp)).eq a b]

/-- In a diagonal evaluation of a finite real derivative with one argument
replaced, its position is irrelevant. The regularity is exactly the order of
the derivative. -/
theorem finiteDerivative_update_eq_last {n : ℕ}
    (hf : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) f x) (w v : E) (j : Fin (n+1)) :
    iteratedFDeriv ℝ (n+1) f x (Function.update (fun _ => w) j v) =
      iteratedFDeriv ℝ (n+1) f x (Fin.snoc (fun _ => w) v) := by
  induction n generalizing x with
  | zero =>
    congr 1
    funext k
    have hj : j = 0 := by omega
    subst j
    fin_cases k
    simp [Fin.snoc]
  | succ n ih =>
    have hcast : (↑(n+1) + 1 : WithTop ℕ∞) = (↑n + 2 : WithTop ℕ∞) := by
      push_cast
      rw [add_assoc]
      norm_num
    rw [hcast] at hf
    have horder : (1 : WithTop ℕ∞) + (↑(n+1) : WithTop ℕ∞) ≤ ↑n+2 := by
      push_cast
      rw [add_left_comm (1 : WithTop ℕ∞) (↑n)]
      norm_num
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (n+1) f) x :=
      (hf.iteratedFDeriv_right horder : ContDiffAt ℝ 1 _ x).differentiableAt (by norm_num)
    have ht (j : Fin (n+1)) :
        iteratedFDeriv ℝ (n+2) f x (Fin.cons w (Function.update (fun _ => w) j v)) =
          iteratedFDeriv ℝ (n+2) f x (Fin.cons w (Fin.snoc (fun _ => w) v)) := by
      have he : (fun y => iteratedFDeriv ℝ (n+1) f y (Function.update (fun _ => w) j v)) =ᶠ[𝓝 x]
          (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.snoc (fun _ => w) v)) := by
        have hfin : (↑n + 2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
          change (↑n + ↑(2 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)
          rw [← Nat.cast_add, ← WithTop.coe_natCast]
          exact fun he => ENat.natCast_ne_top (n+2) (WithTop.coe_injective he)
        filter_upwards [hf.eventually hfin] with y hy
        exact ih (hy.of_le (by gcongr <;> norm_num)) j
      rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
      simp only [Fin.cons_zero, Fin.tail_cons]
      rw [he.fderiv_eq]
    have hlast : Fin.snoc (fun _ : Fin (n+1) => w) v =
        Fin.cons (α := fun _ => E) w (Fin.snoc (fun _ : Fin n => w) v : Fin (n+1) → E) := by
      ext k
      refine Fin.lastCases ?_ (fun k => ?_) k
      · rw [Fin.snoc_last]
        change v = Fin.cons (α := fun _ => E) w (Fin.snoc (fun _ : Fin n => w) v) (Fin.last n).succ
        simp
      · refine Fin.cases ?_ (fun l => ?_) k
        · simp [Fin.snoc, Fin.cons]
        · simp [Fin.snoc, Fin.cons]
    rw [hlast]
    refine Fin.cases ?_ (fun k => ?_) j
    · have h0 : Function.update (fun _ : Fin (n+2) => w) 0 v =
          Fin.cons v (Fin.cons w (fun _ : Fin n => w)) := by
        ext k
        refine Fin.cases ?_ (fun l => ?_) k
        · simp
        · simp [Function.update, Fin.cons, Fin.cases]
          cases l using Fin.cases <;> rfl
      have hfirst : Function.update (fun _ : Fin (n+1) => w) 0 v =
          Fin.cons v (fun _ : Fin n => w) := by
        ext k
        exact Fin.cases (by simp) (fun l => by simp) k
      rw [h0, head_two_directions hf, ← hfirst]
      exact ht 0
    · have he : Function.update (fun _ : Fin (n+2) => w) k.succ v =
          Fin.cons w (Function.update (fun _ : Fin (n+1) => w) k v) := by
        ext j
        have hzero : (0 : Fin (n+2)) ≠ k.succ := by
          intro h
          have hh := congrArg Fin.val h
          simp at hh
        exact Fin.cases (by rw [Fin.cons_zero, Function.update_of_ne hzero])
          (fun l => by simp [Function.update]) j
      rw [he]
      exact ht k

/-- In finite real differentiability the first argument of an iterated
derivative can be moved to the end, retaining the order of the other inputs. -/
theorem finiteDerivative_cons_eq_snoc {n : ℕ}
    (hf : ContDiffAt ℝ ((n : WithTop ℕ∞)+1) f x) (v : E) (m : Fin n → E) :
    iteratedFDeriv ℝ (n+1) f x (Fin.cons v m) =
      iteratedFDeriv ℝ (n+1) f x (Fin.snoc m v) := by
  induction n generalizing x with
  | zero =>
    congr 1
    funext j
    fin_cases j
    simp [Fin.snoc]
  | succ n ih =>
    have hcast : (↑(n+1) + 1 : WithTop ℕ∞) = (↑n + 2 : WithTop ℕ∞) := by
      push_cast
      rw [add_assoc]
      norm_num
    rw [hcast] at hf
    have horder : (1 : WithTop ℕ∞) + (↑(n+1) : WithTop ℕ∞) ≤ ↑n+2 := by
      push_cast
      rw [add_left_comm (1 : WithTop ℕ∞) (↑n)]
      norm_num
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ (n+1) f) x :=
      (hf.iteratedFDeriv_right horder : ContDiffAt ℝ 1 _ x).differentiableAt (by norm_num)
    let tail := Fin.tail m
    have he : (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.cons v tail)) =ᶠ[𝓝 x]
        (fun y => iteratedFDeriv ℝ (n+1) f y (Fin.snoc tail v)) := by
      have hfin : (↑n + 2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        change (↑n + ↑(2 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞)
        rw [← Nat.cast_add, ← WithTop.coe_natCast]
        exact fun h => ENat.natCast_ne_top (n+2) (WithTop.coe_injective h)
      filter_upwards [hf.eventually hfin] with y hy
      exact ih (hy.of_le (by gcongr; norm_num)) tail
    have hm : Fin.cons (m 0) tail = m := Fin.cons_self_tail m
    have htail : iteratedFDeriv ℝ (n+2) f x (Fin.cons (m 0) (Fin.cons v tail)) =
        iteratedFDeriv ℝ (n+2) f x (Fin.cons (m 0) (Fin.snoc tail v)) := by
      rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
      simp only [Fin.tail_cons, Fin.cons_zero]
      rw [he.fderiv_eq]
    calc
      _ = iteratedFDeriv ℝ (n+2) f x (Fin.cons v (Fin.cons (m 0) tail)) := by rw [hm]
      _ = iteratedFDeriv ℝ (n+2) f x (Fin.cons (m 0) (Fin.cons v tail)) :=
        head_two_directions hf v (m 0) tail
      _ = iteratedFDeriv ℝ (n+2) f x (Fin.cons (m 0) (Fin.snoc tail v)) := htail
      _ = _ := by rw [Fin.cons_snoc_eq_snoc_cons, hm]

end GarrenBoozer.NearAxis
