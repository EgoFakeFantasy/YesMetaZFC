import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameGraph

/-! # 经中间层复合两张读名图

先在 K 内取第一张图对中间有效域的原像。下层合法性也要加上这道
限制；不能把能读到的任意中间层对象都当成下一份真名。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω X Y T D E F G H : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在 K 中取逆像，不要求整张图全局可逆。 -/
theoremₛ Dj_core_d.names_preimage_l (hw : M.IsOmega ω) (cd : Dj_core_d k ω D)
    (ce : Dj_core_d k ω E) (cf : Dj_core_d k ω F) :
    ∃ U, Dj_core_d k ω U ∧
      ∀ x, M.mem x U ↔ M.mem x D ∧ ∃ y, M.mem y E ∧ Rd_entry_d x y F := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))
    delta0 := deltaₛ .existsMem _ (rd_entry0_delta_l ..) }
  let ξ : Env M 2 := ⟨Fin.cases E (fun _ => F),fun _ => F⟩
  obtain_dep ⟨U,cu,sep⟩ := cd.sep_l Z hw φ ξ (Fin.cases ce (fun _ => cf))
  refine ⟨U,cu,fun x => (sep x).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read,φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
  rfl

variable {a A R b B S c C V : M.Domain}
variable {low : Spred_d I a X A R} {mid : Spred_d I b Y B S} {high : Spred_d I c T C V}
local_alias "L" => smdl_structure_l I (R := R) low.1.2.1
local_alias "N" => smdl_structure_l I (R := S) mid.1.2.1
local_alias "W" => smdl_structure_l I (R := V) high.1.2.1

/-- 复合图给出实际低名到高值的呈现；附上逐项精确合成方程。 -/
theoremₛ Dj_names_d.compose_l (hw : M.IsOmega ω) (ct : Dj_core_d k ω T)
    (f : Dj_names_d k ω low mid D F) (g : Dj_names_d k ω mid high E G) :
    ∃ U H, Dj_names_d k ω low high U H ∧
      (∀ x, M.mem x U ↔ M.mem x D ∧ ∃ y, M.mem y E ∧ Rd_entry_d x y F) ∧
      ∀ x, M.mem x U → ∀ z, M.mem z T →
        (Rd_entry_d x z H ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y F ∧ Rd_entry_d y z G) := by
  obtain_dep ⟨U,cu,dom⟩ := f.domain.names_preimage_l Z hw g.domain f.graph
  have uf x (xu : M.mem x U) := ((dom x).mp xu).1
  have ff := (fn0_function_l k f.fn).1.2
  have gg := (fn0_function_l k g.fn).1.2
  obtain_dep ⟨J,cj,fn,cut⟩ := cu.restrict_names_l Z hw g.domain f.graph (by
    intro x xu
    obtain_dep ⟨y,ye,xy⟩ := ((dom x).mp xu).2
    exact ⟨y,ye,fun z _ => ⟨fun xz => ff x z y xz xy,fun eq => eq.symm ▸ xy⟩⟩)
  obtain_dep ⟨H,ch,hfn,run⟩ := cu.comp_l Z hw g.domain ct cj g.graph fn g.fn
  have hh := (fn0_function_l k hfn).1.2
  have val x (xu : M.mem x U) z (_ : M.mem z T) :
      Rd_entry_d x z H ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y F ∧ Rd_entry_d y z G := by
    obtain_dep ⟨y,ye,w,_,jy,yw,xw⟩ := run x xu
    have xy := (cut x xu y ye).mp jy
    constructor
    · intro xz
      obtain rfl := hh x z w xz xw
      exact ⟨y,ye,xy,yw⟩
    · rintro ⟨q,_,xq,qz⟩
      obtain rfl := ff x q y xq xy
      exact (gg _ w z yw qz) ▸ xw
  refine ⟨U,H,⟨cu,ch,fun x xu => f.sub x (uf x xu),hfn,?_,?_,?_⟩,dom,val⟩
  · intro z zt
    obtain_dep ⟨y,ye,yz⟩ := g.onto z zt
    obtain_dep ⟨x,xd,xy⟩ := f.onto y (g.sub y ye)
    have xu := (dom x).mpr ⟨xd,y,ye,xy⟩
    exact ⟨x,xu,(val x xu z zt).mpr ⟨y,ye,xy,yz⟩⟩
  · obtain ⟨P,qP,law⟩ := f.read g.legal true
    refine (f.legal.conj_l qP).iff_l fun x => Iff.trans ?_ (dom (x 0).val).symm
    apply and_congr_right
    intro xd
    obtain_dep ⟨y,yy,xy⟩ := f.fn.2.1 _ xd
    have eq : P x ↔ M.mem y E :=
      law x (fun _ => ⟨y,yy⟩) (Fin.cases ⟨xd,xy⟩ (fun i => i.elim0))
    refine eq.trans ⟨fun ye => ⟨y,ye,xy⟩,?_⟩
    rintro ⟨w,we,xw⟩
    exact (ff _ w y xw xy) ▸ we
  · intro n P qP o
    obtain ⟨V₁,qV,up⟩ := g.read qP o
    obtain ⟨V₀,qU,dn⟩ := f.read qV true
    refine ⟨V₀,qU,fun x z xz => ?_⟩
    have slot (i : Fin n) : ∃ y : N.Domain,
        M.mem y.val E ∧ Rd_entry_d (x i).val y.val F ∧ Rd_entry_d y.val (z i).val G := by
      obtain_dep ⟨y,ye,xy,yz⟩ := (val _ (xz i).1 _ (z i).property).mp (xz i).2
      exact ⟨⟨y,g.sub y ye⟩,ye,xy,yz⟩
    obtain ⟨y,hy⟩ := Classical.axiomOfChoice slot
    exact (dn x y (fun i => ⟨uf _ (xz i).1,(hy i).2.1⟩)).trans
      (up y z (fun i => ⟨(hy i).1,(hy i).2.2⟩))

end YesMetaZFC.SetTheory.InnerModel
