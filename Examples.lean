import MagneticConfinement.FiniteJets
import MagneticConfinement.Vacuum

open Polynomial

-- A parameter-square coefficient carries twice the single-mode derivative.
example (d : ℂ) (p : ℂ[X]) :
    (GarrenBoozer.NearAxis.modeDerivative d p).coeff 2 = (2*d)*p.coeff 2 :=
  (GarrenBoozer.NearAxis.modeDerivative_first_second d p).2

-- Products of raywise finite Taylor jets use the polynomial product.
example {n : ℕ} {f g : GarrenBoozer.NearAxis.Transverse → ℝ}
    {p q : GarrenBoozer.NearAxis.DiskPolynomial ℝ}
    (hf : GarrenBoozer.NearAxis.DiskPeano n f p)
    (hg : GarrenBoozer.NearAxis.DiskPeano n g q) :
    GarrenBoozer.NearAxis.DiskPeano n (f * g) (GarrenBoozer.NearAxis.truncate n (p*q)) :=
  hf.mul hg

#check GarrenBoozer.Vacuum.exists_modal_harmonicPolynomial
