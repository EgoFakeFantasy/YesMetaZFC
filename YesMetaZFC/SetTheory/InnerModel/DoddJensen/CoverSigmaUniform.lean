import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSigmaExtender

/-! # 逐坐标的 Σ₁ 见证

从每一行均成立的存在式，选出沿原种子同时实现见证的一个代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ R α X c E G L : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d R α X)
  (src : Spred_d I c X R E) (pool : Dj_sigma_pool_d k ω κ c X G) (sub : M.MemberSubset κ X)
local_alias "N" => smdl_structure_l I (R := E) src.1.2.1
local_alias "B" => {v // M.mem v X}
include hw oa lx src pool sub

/-- 代表库不预设任一集合满足收集；用内部程序统一选择。 -/
theoremₛ Dj_sigma_pool_d.uniform_l {n} (h : Fin n → M.Domain) (hg : ∀ r, M.mem (h r) G)
    {φ : Formula 1 (n+1)} (hp : Pr_sigma1_d φ) (cp : φ.FreeClosed)
    (all : ∀ i, M.mem i κ → ∃ ρ : Env N n,
      (∀ r, Rd_entry_d i (ρ.bound r).val (h r)) ∧ ∃ t, Formula.satisfies (ρ.push t) φ) :
    ∃ g, M.mem g G ∧ ∀ i, M.mem i κ → ∃ ρ : Env N (n+1),
      (∀ r, Rd_entry_d i (ρ.bound r).val (Fin.cases g h r)) ∧ Formula.satisfies ρ φ := by
  let W (x : Fin 2 → B) (y : Fin n → B) :=
    Formula.satisfies ((⟨y,fun _ => x 0⟩ : Env N n).push (x 0)) φ
  let σ : Fin (n+1) → Fin (2+n) ⊕ B :=
    Fin.cases (.inl (Fin.castAdd n (0 : Fin 2))) (fun j => .inl (Fin.natAdd 2 j))
  have pred : Dj_query_d N (n := 2+n) (fun x =>
      W (fun i => x (Fin.castAdd n i)) (fun j => x (Fin.natAdd 2 j))) :=
    ⟨n+1,φ,σ,hp,cp,fun _ => Formula.closed_env_l _ cp (funext (Fin.cases rfl (fun _ => rfl)))⟩
  obtain ⟨Q,p,test⟩ := pool.values_l Z hw oa lx src h hg (fun _ => 1) (P := W) pred
  obtain ⟨b,θ,ρ,hp',cp',run⟩ := p.binary_l
  have ex (x : B) (hx : M.mem x.val κ) : ∃ y, Formula.satisfies ((ρ.push x).push y) θ := by
    obtain ⟨ξ,ie,u,s⟩ := all x.val hx
    exact ⟨u,(run x u).mpr ((test _ (fun _ => hx)).mpr
      ⟨ξ.bound,ie,(Formula.closed_env_l _ cp (ρ := ξ.push u) (η := (⟨ξ.bound,fun _ => u⟩ : Env N n).push u) rfl).mp s⟩)⟩
  obtain_dep ⟨g,gg,sel⟩ := pool.select_l Z hw oa lx src sub hp' cp' ρ ex
  refine ⟨g,gg,fun i ik => ?_⟩
  obtain_dep ⟨z,zx,iz⟩ := ((pool _).mp gg).1.2.1 i ik
  let x : B := ⟨i,sub i ik⟩
  let u : B := ⟨z,zx⟩
  obtain_dep ⟨y,iy,s⟩ := (test (Fin.cases (n := 1) (motive := fun _ => B) u
    (fun _ => x)) (fun _ => ik)).mp ((run x u).mp (sel x u iz))
  exact ⟨(⟨y,fun _ => u⟩ : Env N n).push u, Fin.cases iz (fun j => iy j),s⟩

end YesMetaZFC.SetTheory.InnerModel
