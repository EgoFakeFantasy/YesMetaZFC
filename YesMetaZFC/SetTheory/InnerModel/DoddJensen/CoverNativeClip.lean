import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNativePick

/-! # 相邻读名库存的精确相容性

低层代表原样属于高层库存。反之，高层代表在所有取低层值的行上
由同一低层代表实现，而非要求整张高层代表本身属于低层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ c X R E d T S V L δ A j G F m : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {src : Spred_d I c X R E} {dst : Spred_d I d T S V}
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "P" => smdl_structure_l I (R := V) dst.1.2.1
variable (real : Dj_real_d k κ L δ δ A j X G T F)

variable (pick : Dj_table_uniform_d k src κ G) (trc : Dj_table_trace_d k src κ L G)
  (sub : M.MemberSubset L X) (sk : M.MemberSubset κ X)
  {u : M.Domain} (ug : M.mem u G) (uid : ∀ i, M.mem i κ → Rd_entry_d i i u)
  (main : Dj_principal_d κ δ X G T F m)
include real pick trc sub sk ug uid main
variable {D H B U : M.Domain}
  (fn : Fn0_d D B H) (db : M.MemberSubset D X) (xb : M.MemberSubset X B)
  (onto : ∀ y, M.mem y B → ∃ x, M.mem x D ∧ Rd_entry_d x y H)
  (read : Dj_query_d N (n := 2) (fun x => Rd_entry_d (x 0).val (x 1).val H))
  (stock : Dj_named_pool_d k ω κ D H B G U)
include fn db read stock

include xb onto in
theoremₛ Dj_real_d.native_include_l (core : ∀ h, M.mem h G → Dj_core_d k ω h) :
    M.MemberSubset G U := by
  intro h hg
  have fh := real.functions _ hg
  obtain_dep ⟨g,gg,sel⟩ := real.binary_pick_l Z (src := src) pick trc sub sk ug uid main
    (H := fun x y => Rd_entry_d y.val x.val H) read hg
  have fg := real.functions _ gg
  have run i (ik : M.mem i κ) : ∃ y, M.mem y X ∧ Rd_entry_d i y h ∧
      ∃ x, M.mem x D ∧ Rd_entry_d i x g ∧ Rd_entry_d x y H := by
    obtain_dep ⟨y,yx,iy⟩ := fh.2.1 _ ik
    obtain_dep ⟨t,td,ty⟩ := onto _ (xb _ yx)
    obtain ⟨x,ix,xy⟩ := sel _ ik ⟨y,yx⟩ iy ⟨⟨t,db _ td⟩,ty⟩
    exact ⟨y,yx,iy,_,(fn.bound_l xy).1,ix,xy⟩
  have gd : Fn0_d κ D g := fg.retarget_l (by
    intro i x ix
    obtain_dep ⟨_,_,_,x',xd,ix',_⟩ := run i (fg.bound_l ix).1
    exact (fn0_function_l k fg).1.2 i x' x ix' ix ▸ xd)
  refine (stock _).mpr ⟨fh.retarget_l (fun _ _ iy => xb _ (fh.bound_l iy).2),
    core _ hg,g,gg,gd,fun i ik x _ y _ ix => ?_⟩
  obtain_dep ⟨y',_,iy',x',_,ix',xy'⟩ := run i ik
  obtain rfl := (fn0_function_l k fg).1.2 i x' x ix' ix
  exact ⟨fun iy => (fn0_function_l k fh).1.2 i y' y iy' iy ▸ xy',
    fun xy => (fn0_function_l k fn).1.2 x' y' y xy' xy ▸ iy'⟩

theoremₛ Dj_real_d.native_clip_l {h} (hu : M.mem h U) :
    ∃ g, M.mem g G ∧ ∀ i y, Rd_entry_d i y h → M.mem y X → Rd_entry_d i y g := by
  obtain_dep ⟨r,rg,rd,values⟩ := stock.coordinates_l Z hu
  let b : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)
  obtain_dep ⟨g,gg,sel⟩ := real.binary_pick_l Z (src := src) pick trc sub sk ug uid main
    (H := fun x y => Rd_entry_d x.val y.val H) (read.rename_l b) rg
  refine ⟨g,gg,fun i y iy yx => ?_⟩
  obtain ⟨ik,yb⟩ := ((stock _).mp hu).1.bound_l iy
  obtain_dep ⟨x,xd,ix⟩ := rd.2.1 i ik
  have xy := (values _ ik x ix y yb).mp iy
  obtain ⟨z,iz,xz⟩ := sel i ik ⟨x,db x xd⟩ ix ⟨⟨y,yx⟩,xy⟩
  exact (fn0_function_l k fn).1.2 x z.val y xz xy ▸ iz

end YesMetaZFC.SetTheory.InnerModel
