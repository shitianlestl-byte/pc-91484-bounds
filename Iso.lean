import Std
/- Exact second calculation of the sign mask of minus the Sylvester
   determinant. See isosceles.md for the digit bounds and the link to the
   geometric equations. Direct kernel reduction. -/
namespace Iso
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 1500

def base : Nat := 2^192
def raw (t u : Int) : Int :=
  let g0 : Int := (-384)*t^0*u^0 + (-576)*t^1*u^0 + (-320)*t^2*u^0 + (-64)*t^3*u^0 + (-288)*t^1*u^1 + (-528)*t^2*u^1 + (-384)*t^3*u^1 + (-128)*t^4*u^1 + (-16)*t^5*u^1
  let h0 : Int := (-576)*t^0*u^0 + (-640)*t^1*u^0 + (-192)*t^2*u^0 + (-288)*t^0*u^1 + (-1056)*t^1*u^1 + (-1152)*t^2*u^1 + (-512)*t^3*u^1 + (-80)*t^4*u^1
  let g1 : Int := (-480)*t^1*u^0 + (-496)*t^2*u^0 + (-128)*t^3*u^0 + (1152)*t^1*u^1 + (1824)*t^2*u^1 + (1104)*t^3*u^1 + (304)*t^4*u^1 + (32)*t^5*u^1
  let h1 : Int := (-480)*t^0*u^0 + (-992)*t^1*u^0 + (-384)*t^2*u^0 + (1152)*t^0*u^1 + (3648)*t^1*u^1 + (3312)*t^2*u^1 + (1216)*t^3*u^1 + (160)*t^4*u^1
  let g2 : Int := (-176)*t^2*u^0 + (-64)*t^3*u^0 + (1008)*t^2*u^1 + (1116)*t^3*u^1 + (452)*t^4*u^1 + (64)*t^5*u^1 + (540)*t^3*u^2 + (792)*t^4*u^2 + (456)*t^5*u^2 + (120)*t^6*u^2 + (12)*t^7*u^2
  let h2 : Int := (-352)*t^1*u^0 + (-192)*t^2*u^0 + (2016)*t^1*u^1 + (3348)*t^2*u^1 + (1808)*t^3*u^1 + (320)*t^4*u^1 + (1620)*t^2*u^2 + (3168)*t^3*u^2 + (2280)*t^4*u^2 + (720)*t^5*u^2 + (84)*t^6*u^2
  let g3 : Int := (132)*t^3*u^1 + (92)*t^4*u^1 + (16)*t^5*u^1 + (-540)*t^3*u^2 + (-792)*t^4*u^2 + (-456)*t^5*u^2 + (-120)*t^6*u^2 + (-12)*t^7*u^2
  let h3 : Int := (396)*t^2*u^1 + (368)*t^3*u^1 + (80)*t^4*u^1 + (-1620)*t^2*u^2 + (-3168)*t^3*u^2 + (-2280)*t^4*u^2 + (-720)*t^5*u^2 + (-84)*t^6*u^2

  let n := 2*t^2+6*t+6
  let p := 2*t^2+3*t
  let m := 4*(t+2)
  let w := 2*u*t^2*(t+3)+4*t
  let z := t*(t+3)
  let v0 := 4*n*g1-z*m*h0
  let v1 := 4*(2*n*g2+(n+p)*g1)-z*(m*h1+w*h0)
  let v2 := 4*(3*n*g3+2*(n+p)*g2+p*g1)-z*(m*h2+w*h1)
  let v3 := 4*(3*(n+p)*g3+2*p*g2)-z*(m*h3+w*h2)
  let v4 := 4*3*p*g3-z*w*h3
  -- Reduce the quartic modulo the cubic, then use a 3 by 3 Bezout matrix.
  let r := g3*v3-g2*v4
  let s0 := g3*g3*v0-r*g0
  let s1 := g3*g3*v1-r*g1-g3*v4*g0
  let s2 := g3*g3*v2-r*g2-g3*v4*g1
  let a := g1*s0-g0*s1
  let b := g2*s0-g0*s2
  let c := g3*s0
  let d := c+g2*s1-g1*s2
  let e := g3*s1
  let f := g3*s2
  (a*(d*f-e*e)-b*(b*f-c*e)+c*(b*e-c*d)) / g3^5

def value : Int := raw (1+base) (1+base^62)
def mask : Nat := (base^1116-1)/(base-1)*(base/2)

theorem determinantPositive : value > 0 := by decide
theorem maskOK : ((value.toNat + mask) &&& mask) = mask := by decide
theorem strictTerm : (value.toNat / base^62) % base > 0 := by decide

#print axioms determinantPositive
#print axioms maskOK
#print axioms strictTerm
end Iso
