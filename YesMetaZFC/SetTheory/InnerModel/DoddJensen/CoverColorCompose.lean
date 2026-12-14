import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverColorStep

/-! # 复合读名不改变高层的长幂代表

取第一张图对第二张图有效域的真实逆像。反方向要在 K 内
重新造出整条中间代表；仅有逐点的复合见证是不够的。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ A α X c P S B d Q R C e V W D F E G U H J L N :
  M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {low : Spred_d I c X P S} {mid : Spred_d I d B Q R}
  {high : Spred_d I e C V W}
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
  (am : Ra_closed_d P X) (cx : Dj_core_d k ω X) (cp : Dj_core_d k ω P)
  (kx : M.mem κ X) (cb : Dj_core_d k ω B) (f : Dj_names_d k ω low mid D F)
  (g : Dj_names_d k ω mid high E G) (pool : Dj_sigma_pool_d k ω κ c X J)
  (r : Dj_named_pool_d k ω κ D F B J L) (t : Dj_named_pool_d k ω κ E G C L N)

include hw oa lx am cx cp kx cb f g pool r t

theoremₛ Dj_named_pool_d.flatten_l
    (dom : ∀ x, M.mem x U ↔ M.mem x D ∧ ∃ y, M.mem y E ∧ Rd_entry_d x y F)
    (val : ∀ x, M.mem x U → ∀ z, M.mem z C →
      (Rd_entry_d x z H ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y F ∧ Rd_entry_d y z G)) :
    Dj_named_pool_d k ω κ U H C J N := by
  have ff := (fn0_function_l k f.fn).1.2
  intro h
  constructor
  · intro hn
    obtain ⟨fh,ch,_⟩ := (t h).mp hn
    obtain_dep ⟨q,ql,qe,qr⟩ := t.coordinates_l Z hn
    obtain_dep ⟨a,aj,ad,ar⟩ := r.coordinates_l Z ql
    have run i x (ix : Rd_entry_d i x a) : ∃ y, M.mem y E ∧ Rd_entry_d i y q ∧ Rd_entry_d x y F := by
      have ik := (ad.bound_l ix).1
      obtain_dep ⟨y,ye,iy⟩ := qe.2.1 _ ik
      exact ⟨y,ye,iy,(ar i ik x ix y (g.sub y ye)).mp iy⟩
    have au : Fn0_d κ U a := ad.retarget_l (by
      intro i x ix
      obtain_dep ⟨y,ye,_,xy⟩ := run i x ix
      exact (dom x).mpr ⟨(ad.bound_l ix).2,y,ye,xy⟩)
    refine ⟨fh,ch,a,aj,au,?_⟩
    intro i ik x xu z zc ix
    obtain_dep ⟨y,ye,iy,xy⟩ := run i x ix
    refine (qr i ik y iy z zc).trans (Iff.trans ?_ (val x xu z zc).symm)
    constructor
    · exact fun yz => ⟨y,ye,xy,yz⟩
    rintro ⟨b,_,xb,bz⟩
    exact ff x b y xb xy ▸ bz
  · rintro ⟨fh,ch,a,aj,au,read⟩
    obtain_dep ⟨q,ql,back⟩ := r.promote_l Z hw oa lx am cx cp kx cb f pool aj
      (fun _ _ ix => ((dom _).mp (au.bound_l ix).2).1)
    have qb := ((r q).mp ql).1
    have qe : Fn0_d κ E q := qb.retarget_l (by
      intro i y iy
      obtain_dep ⟨x,xu,ix⟩ := au.2.1 i (qb.bound_l iy).1
      obtain_dep ⟨_,b,be,xb⟩ := (dom x).mp xu
      exact ff x b y xb ((back i x ix y (qb.bound_l iy).2).mp iy) ▸ be)
    refine (t h).mpr ⟨fh,ch,q,ql,qe,?_⟩
    intro i ik y ye z zc iy
    obtain_dep ⟨x,xu,ix⟩ := au.2.1 i ik
    have xy := (back i x ix y (g.sub y ye)).mp iy
    refine (read i ik x xu z zc ix).trans ((val x xu z zc).trans ?_)
    constructor
    · rintro ⟨b,_,xb,bz⟩
      exact ff x b y xb xy ▸ bz
    exact fun yz => ⟨y,ye,xy,yz⟩

end YesMetaZFC.SetTheory.InnerModel
