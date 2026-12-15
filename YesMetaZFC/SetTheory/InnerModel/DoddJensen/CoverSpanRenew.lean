import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpanProgram

/-! # 逐次向下解释已输入的双符号询问 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {Γ ω X U c R Y V d S T W j f g D E θ ν p κ δ P η α β t H L μ B ζ γ Q A F τ q a i s u : M.Domain} {Φ : List Lr_formula}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (src : Spred_d I c H P V)
local_alias "N" => smdl_structure_l I (R := V) src.1.2.1
include Z


theoremₛ Dj_coal_d.query_l (hw : M.IsOmega ω)
    (oa : M.IsOrdinal a) (lh : Ja_value_d A a H) (amen : Ra_closed_d P H)
    (r : Dj_coal_d k ω H c R) :
    Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val R) := by
  obtain_dep ⟨a',i,s,prog,read⟩ := r
  exact (prog.query_l Z hw src oa lh amen).iff_l fun x =>
    (read _ (x 0).property _ (x 1).property).symm

theoremₛ Dj_query_d.coal_l (hw : M.IsOmega ω) (tr : M.TransitiveSet H)
    (r : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val R)) :
    Dj_coal_d k ω H c R := by
  obtain ⟨a,i,s,prog,read⟩ := r.binary_code_l Z hw src tr
  exact ⟨a,i,s,prog,fun x xh y yh => (read ⟨y,yh⟩ ⟨x,xh⟩).symm⟩

variable {low : Spred_d I d H Q W}
local_alias "J" => smdl_structure_l I (R := W) low.1.2.1

theoremₛ Dj_names_d.flame_l
    (g : Dj_names_d k ω low src D f)
    (native : Dj_query_d J (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val f))
    {n} {F : (Fin n → N.Domain) → Prop} (q : Dj_query_d N F) (o : Bool) :
    Dj_query_d J (n := n) (fun x => Ra_fq_sign_d o (F x)) := by
  obtain ⟨T,qt,move⟩ := g.read q o
  let E (x y : Fin n → J.Domain) :=
    (∀ i, Rd_entry_d (y i).val (x i).val f) ∧ T y
  have ask : Dj_query_d J (fun x => ∃ y, E x y) := by
    apply Dj_query_d.rows_l (m := n) (n := n) (P := E)
    exact (Dj_query_d.all_l (N := J) (U := fun i z => Rd_entry_d
      (z (Fin.natAdd n i)).val (z (Fin.castAdd n i)).val f)
      (fun i => native.rename_l (Fin.cases (Fin.natAdd n i)
        (fun _ => Fin.castAdd n i)))).conj_l (qt.rename_l (Fin.natAdd n))
  refine ask.iff_l fun x => ⟨?_,?_⟩
  · rintro ⟨y,atx,ty⟩
    exact (move y x (fun i => ⟨(g.fn.bound_l (atx i)).1,atx i⟩)).mp ty
  intro hx
  have hit (i : Fin n) : ∃ z : J.Domain, Rd_entry_d z.val (x i).val f := by
    obtain_dep ⟨z,zd,zx⟩ := g.onto _ (x i).property
    exact ⟨⟨z,g.sub _ zd⟩,zx⟩
  let y := fun i => Classical.choose (hit i)
  have atx := fun i => Classical.choose_spec (hit i)
  exact ⟨y,atx,(move y x (fun i => ⟨(g.fn.bound_l (atx i)).1,atx i⟩)).mpr hx⟩

end YesMetaZFC.SetTheory.InnerModel
