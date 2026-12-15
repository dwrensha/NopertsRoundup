module
public import SmallerNopert.RID.Interval

@[expose] public section
namespace SmallerNopert.RID

def Form.map {R S : Type} (f : R → S) (g : Form R) : Form S :=
  ⟨f g.c,f g.x,f g.y,f g.z,f g.xx,f g.xy,f g.xz,f g.yy,f g.yz,f g.zz⟩
def Gap.map {R S : Type} (f : R → S) (g : Gap R) : Gap S :=
  ⟨g.base.map f,g.a.map f,g.b.map f⟩
def Plane.map {R S : Type} (f : R → S) (p : Plane R) : Plane S := ⟨f p.c,f p.a,f p.b⟩
def Test.map {R S : Type} (f : R → S) (w : Test R) : Test S :=
  ⟨w.gap.map f,w.top.map f,w.neighbors.map (Plane.map f)⟩

def InBox (p : Box) (v : Params ℝ) : Prop :=
  p.s.Has v.s ∧ p.a.Has v.a ∧ p.b.Has v.b ∧ p.x.Has v.x ∧ p.y.Has v.y ∧ p.z.Has v.z

noncomputable section

def Form.linear (v : Params ℝ) (f : Form ℝ) := f.x*v.x + f.y*v.y + f.z*v.z
def Form.quadratic (v : Params ℝ) (f : Form ℝ) :=
  f.xx*(v.x*v.x) + f.xy*(v.x*v.y) + f.xz*(v.x*v.z) +
    f.yy*(v.y*v.y) + f.yz*(v.y*v.z) + f.zz*(v.z*v.z)
def Form.eval (v : Params ℝ) (r : ℝ) (f : Form ℝ) :=
  f.c + r*(f.linear v + r*f.quadratic v)
def Gap.eval (v : Params ℝ) (r a b : ℝ) (g : Gap ℝ) :=
  g.base.eval v r + a*g.a.eval v r + b*g.b.eval v r
def Plane.eval (a b : ℝ) (f : Plane ℝ) := f.c + a*f.a + b*f.b

def alpha (m : Chart) (v : Params ℝ) :=
  if m == .diagonal then v.a else v.s*v.a

def delta (v : Params ℝ) :=
  -(4*(3*v.b))*v.s*v.x + v.s*v.s*v.a*(10*v.y + -(4*v.a)) + -((3*v.b)*(3*v.b))

variable {p : Box} {v : Params ℝ} {m : Chart} {h : ℝ}

theorem linear_has (hv : InBox p v) (f : Form Golden) :
    (lin p (f.map enclose)).Has ((f.map Golden.valHom).linear v) :=
  (((enclose_has _).mul hv.2.2.2.1).add ((enclose_has _).mul hv.2.2.2.2.1)).add
    ((enclose_has _).mul hv.2.2.2.2.2)

theorem quad_has (hv : InBox p v) (f : Form Golden) :
    (quad p (f.map enclose)).Has ((f.map Golden.valHom).quadratic v) := by
  obtain ⟨_,_,_,x,y,z⟩ := hv
  exact ((((((enclose_has _).mul x.sq).add ((enclose_has _).mul (x.mul y))).add
    ((enclose_has _).mul (x.mul z))).add ((enclose_has _).mul y.sq)).add
      ((enclose_has _).mul (y.mul z))).add ((enclose_has _).mul z.sq)

theorem weight_has (m : Chart) (hv : InBox p v) : (weight m p).Has (alpha m v) := by
  unfold weight alpha
  split
  · exact hv.2.1
  · exact hv.1.mul hv.2.1

theorem plane_has (hv : InBox p v) (hh : m.height.Has h) (f : Plane Golden) :
    (plane m p (f.map enclose)).Has ((f.map Golden.valHom).eval (h*alpha m v) (h*v.b)) := by
  have := (enclose_has f.c).add (hh.mul (((enclose_has f.a).mul (weight_has m hv)).add
    ((enclose_has f.b).mul hv.2.2.1)))
  convert this using 1 <;> try rfl
  unfold Plane.eval Plane.map
  ring

theorem bound_has (hv : InBox p v) (hh : m.height.Has h) (f : Gap Golden) :
    (bound m p (f.map enclose)).Has
      ((f.map Golden.valHom).eval v (h*v.s) (h*alpha m v) (h*v.b)) := by
  have hw := weight_has m hv
  have hb := hv.2.2.1
  have hs := hv.1
  have tq := (quad_has hv f.base).add (hh.mul (((quad_has hv f.a).mul hw).add
    ((quad_has hv f.b).mul hb)))
  have tl := (linear_has hv f.base).add (hh.mul ((((linear_has hv f.a).mul hw).add
    ((linear_has hv f.b).mul hb)).add (hs.mul tq)))
  unfold bound
  dsimp only [Gap.map]
  split
  · next he =>
    have ht := (enclose_has f.base.c).add (hh.mul ((((enclose_has f.a.c).mul hv.2.1).add
      ((enclose_has f.b.c).mul hb)).add (hs.mul tl)))
    convert ht using 1 <;> try rfl
    simp only [Gap.eval,Form.eval,Form.map,alpha,he,ite_true]
    ring
  · next he =>
    have ht := (enclose_has f.base.c).add (hh.mul (((enclose_has f.b.c).mul hb).add
      (hs.mul (((enclose_has f.a.c).mul hv.2.1).add tl))))
    convert ht using 1 <;> try rfl
    simp only [Gap.eval,Form.eval,Form.map,alpha,he,Bool.false_eq_true,ite_false]
    ring

theorem better_has (hv : InBox p v) : (better p).Has (delta v) := by
  obtain ⟨s,a,b,x,y,_⟩ := hv
  have t := (point 3).mul b
  have z := ((((point 4).mul t).neg.mul s).mul x).add ((s.sq.mul a).mul
    (((point 10).mul y).add ((point 4).mul a).neg))
  simpa [delta,better] using z.add t.sq.neg

end
end SmallerNopert.RID
end
