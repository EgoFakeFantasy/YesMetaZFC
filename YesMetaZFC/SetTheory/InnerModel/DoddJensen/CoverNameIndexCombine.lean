import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverNameIndex

/-! # 两次归约下的实际序数测试

中间层也要读到 i 本身，而不是 i 的任意一个名字。
取第一张图上给 i 命名的见证，再在第二图上比较。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ U X Y T D E F G H : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {a A R b B S c C V : M.Domain}
variable {low : Spred_d I a X A R} {mid : Spred_d I b Y B S} {high : Spred_d I c T C V}
local_alias "L" => smdl_structure_l I (R := R) low.1.2.1
local_alias "N" => smdl_structure_l I (R := S) mid.1.2.1
local_alias "W" => smdl_structure_l I (R := V) high.1.2.1


theoremₛ Dj_name_index_d.composite_l (sy : M.MemberSubset κ Y) (st : M.MemberSubset κ T)
    (f : Dj_names_d k ω low mid D F)
    (r : Dj_names_d k ω low high U H)
    (iF : Dj_name_index_d k low κ D F) (iG : Dj_name_index_d k mid κ E G)
    (dom : ∀ x, M.mem x U ↔ M.mem x D ∧ ∃ y, M.mem y E ∧ Rd_entry_d x y F)
    (val : ∀ x, M.mem x U → ∀ z, M.mem z T →
      (Rd_entry_d x z H ↔ ∃ y, M.mem y E ∧ Rd_entry_d x y F ∧ Rd_entry_d y z G)) :
    Dj_name_index_d k low κ U H := by
  obtain ⟨P,qP,a⟩ := iF
  obtain ⟨Q,qQ,bq⟩ := iG
  obtain ⟨V₀,qV,read⟩ := f.read qQ true
  let s : Fin 2 → Fin 3 := Fin.cases 0 (fun _ => 2)
  let t : Fin 2 → Fin 3 := Fin.cases 1 (fun _ => 0)
  have qr := ((qP.rename_l s).conj_l (qV.rename_l t)).exists_l
  have qd := r.legal.rename_l (m := 2) (fun _ => 0)
  refine ⟨_,qd.conj_l qr,fun x ik => and_congr_right fun xu => ?_⟩
  obtain_dep ⟨xd,y,ye,xy⟩ := (dom _).mp xu
  let v : N.Domain := ⟨y,(f.fn.bound_l xy).2⟩
  let i : N.Domain := ⟨(x 1).val,sy _ ik⟩
  let pair : Fin 2 → N.Domain := Fin.cases v (fun _ => i)
  have test (w : L.Domain) (wd : M.mem w.val D) (wi : Rd_entry_d w.val i.val F) :
      V₀ (fun j => Fin.cases w x (t j)) ↔ Rd_entry_d (x 0).val i.val H := by
    refine (read _ pair (Fin.cases ⟨xd,xy⟩ (Fin.cases ⟨wd,wi⟩ (fun j => j.elim0)))).trans ?_
    refine (bq pair ik).trans (Iff.trans ?_ (val _ xu _ (st _ ik)).symm)
    constructor
    · exact fun h => ⟨y,ye,xy,h.2⟩
    · rintro ⟨z,_,xz,zi⟩
      have eq := (fn0_function_l k f.fn).1.2 _ z y xz xy
      refine ⟨ye,?_⟩
      change Rd_entry_d y i.val G
      exact eq ▸ zi
  constructor
  · rintro ⟨w,pw,vw⟩
    obtain ⟨wd,wi⟩ := (a (fun j => Fin.cases (motive := fun _ => L.Domain) w x (s j)) ik).mp pw
    exact (test w wd wi).mp vw
  · intro xi
    obtain_dep ⟨w,wd,wi⟩ := f.onto _ i.property
    let z : L.Domain := ⟨w,f.sub _ wd⟩
    exact ⟨z,(a (fun j => Fin.cases (motive := fun _ => L.Domain) z x (s j)) ik).mpr ⟨wd,wi⟩,(test z wd wi).mpr xi⟩

theoremₛ Dj_names_d.index_compose_l (hw : M.IsOmega ω) (ct : Dj_core_d k ω T)
    (sy : M.MemberSubset κ Y) (st : M.MemberSubset κ T)
    (f : Dj_names_d k ω low mid D F) (g : Dj_names_d k ω mid high E G)
    (iF : Dj_name_index_d k low κ D F) (iG : Dj_name_index_d k mid κ E G) :
    ∃ U H, Dj_names_d k ω low high U H ∧ Dj_name_index_d k low κ U H := by
  obtain_dep ⟨U,H,r,dom,val⟩ := f.compose_l Z hw ct g
  exact ⟨U,H,r,iF.composite_l Z sy st f r iG dom val⟩

end YesMetaZFC.SetTheory.InnerModel
