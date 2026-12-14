import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameMachine
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenWindow

/-! # 用实际名表将低层程序送进高层长超幂

高层代表是 K 中的函数。它不必属于高层，更不必在高层可由一条
Σ₁ 程序给出；所需的程序只在末次归约的低层运行。实际图和全部
内部坐标均由模型自身量化。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ D F C G U : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_named_pool_d / dj_named_pool_m (ω κ D F C G U) in M using k, k.1 :=
  ⟪∀ h, h ∈ U ↔ Fn0_d(κ,C,h) ∧ Dj_core_d(ω,h) ∧
    ∃ g ∈ G, Fn0_d(κ,D,g) ∧ ∀ i ∈ κ, ∀ x ∈ D, ∀ y ∈ C,
      rd_entry0_sat_l(i,x,g) → (rd_entry0_sat_l(i,y,h) ↔ rd_entry0_sat_l(x,y,F))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theoremₛ dj_named_pool_l : ∃ U, Dj_named_pool_d k ω κ D F C G U := by
  obtainₛ V, space := ⟪κ ⟶ C⟫ using I
  obtainₛ U, sep := ⟪h ∈ V | Dj_core_d(ω,h) ∧
    ∃ g ∈ G, Fn0_d(κ,D,g) ∧ ∀ i ∈ κ, ∀ x ∈ D, ∀ y ∈ C,
      rd_entry0_sat_l(i,x,g) → (rd_entry0_sat_l(i,y,h) ↔ rd_entry0_sat_l(x,y,F))⟫ via Z
  exact ⟨U,fun h => (sep h).trans (and_congr
    ((space h).trans ⟨fn0_of_function_l k,fn0_function_l k⟩) Iff.rfl)⟩

theoremₛ Dj_named_pool_d.coordinates_l (stock : Dj_named_pool_d k ω κ D F C G U)
    {h} (hu : M.mem h U) :
    ∃ g, M.mem g G ∧ Fn0_d κ D g ∧ ∀ i, M.mem i κ → ∀ x, Rd_entry_d i x g →
      ∀ y, M.mem y C → (Rd_entry_d i y h ↔ Rd_entry_d x y F) := by
  obtain_dep ⟨_,_,g,gg,fn,rep⟩ := (stock h).mp hu
  exact ⟨g,gg,fn,fun i ik x ix y yc => rep i ik x (fn.bound_l ix).2 y yc ix⟩

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}
variable {ω κ A α X c P S C d Q R D F G U : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
  {low : Spred_d I c X P S} {high : Spred_d I d C Q R} (am : Ra_closed_d P X)
  (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P) (kx : M.mem κ X)
  (ax : M.mem A X) (cc : Dj_core_d k ω C)
  (f : Dj_names_d k ω low high D F) (pool : Dj_sigma_pool_d k ω κ c X G)
  (stock : Dj_named_pool_d k ω κ D F C G U)
local_alias "N" => smdl_structure_l I (R := S) low.1.2.1
local_alias "H" => smdl_structure_l I (R := R) high.1.2.1
local_alias "B" => {v // M.mem v X}
local_alias "W" => {v // M.mem v C}

include hw oa lx am cx cp kx cc f pool stock

/-- 从逐点合法的程序构造 K 中的实际复合函数，供应原长幂的代表。 -/
theoremₛ Dj_named_pool_d.promote_l {g} (gg : M.mem g G)
    (leg : ∀ i x, Rd_entry_d i x g → M.mem x D) :
    ∃ h, M.mem h U ∧ ∀ i x, Rd_entry_d i x g → ∀ y, M.mem y C →
      (Rd_entry_d i y h ↔ Rd_entry_d x y F) := by
  have ug := ((pool g).mp gg).1
  have gd : Fn0_d κ D g := by
    refine ⟨?_,?_,fun i ik y _ z _ iy iz => (fn0_function_l k ug).1.2 i y z iy iz⟩
    · intro t tg
      obtain_dep ⟨i,ik,x,_,tag⟩ := ug.1 t tg
      exact ⟨i,ik,x,leg i x ⟨t,tag,tg⟩,tag⟩
    · intro i ik
      obtain_dep ⟨x,_,ix⟩ := ug.2.1 i ik
      exact ⟨x,leg i x ix,ix⟩
  have cg := pool.amen_core_l Z hw oa lx low am cx cp kx gg
  obtain_dep ⟨h,ch,fn,val⟩ := (cx.transitive_l Z kx).comp_l Z hw f.domain cc cg f.graph gd f.fn
  have read i x (ix : Rd_entry_d i x g) y (_ : M.mem y C) :
      Rd_entry_d i y h ↔ Rd_entry_d x y F := by
    obtain_dep ⟨x',_,y',_,ix',xy',iy'⟩ := val i (gd.bound_l ix).1
    obtain rfl := (fn0_function_l k gd).1.2 i x' x ix' ix
    exact ⟨fun iy => ((fn0_function_l k fn).1.2 i y' y iy' iy) ▸ xy',
      fun xy => ((fn0_function_l k f.fn).1.2 x' y' y xy' xy) ▸ iy'⟩
  exact ⟨h,(stock h).mpr ⟨fn,ch,g,gg,gd,fun i _ x _ y yc ix => read i x ix y yc⟩,read⟩

end YesMetaZFC.SetTheory.InnerModel
