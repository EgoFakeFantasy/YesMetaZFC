import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTableLos

/-! # 原层和读名层分别提供真值与选择

在最底层并没有把恒等图假定成双向有符号读名。这里直接从
该层的顺从性和第一投影下界取得所需两项；向上时用读名传递。
-/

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

variable {η L ρ : M.Domain} (ke : M.mem κ η) (le : M.IsLimitOrdinal η)
  (ll : Ja_value_d A η L) (inc : M.MemberSubset L X) (proj : Ra_pr1_d k ω c X ρ)
  (kp : M.mem κ ρ) (old : ∀ u, M.mem u X → M.MemberSubset u κ → M.mem u L)

include hw oa lx am pool proj kp old

theoremₛ Dj_sigma_pool_d.table_trace_l (sk : M.MemberSubset κ X) :
    Dj_table_trace_d k low κ L G := by
  intro n h hg φ hp cp
  let V (x : Fin n → B) := Formula.satisfies (⟨x,fun _ => Classical.choice N.nonempty⟩ : Env N n) φ
  have q : Dj_query_d N V := ⟨n,φ,Sum.inl,hp,cp,fun _ => Iff.rfl⟩
  obtain ⟨T,r,run⟩ := pool.amen_values_l Z hw oa lx low am h hg (fun _ => (0 : Fin 1))
    (P := fun _ y => V y) (q.rename_l (Fin.natAdd 1))
  obtain ⟨a,ψ,ξ,p,c,law⟩ := r.unary_l
  obtain_dep ⟨J,jl,jk,test⟩ := proj.amen_formula_l Z lx low hw kp old p c ξ
  refine ⟨J,jl,jk,fun i ik ρ e => ?_⟩
  let z : B := ⟨i,sk _ ik⟩
  refine (test z ik).trans ((law z).trans ((run (fun _ => z) (fun _ => ik)).trans ?_))
  constructor
  · rintro ⟨y,v,sat⟩
    exact (Formula.closed_env_l _ cp (ρ := (⟨y,fun _ => Classical.choice N.nonempty⟩ : Env N n)) (η := ρ)
      (funext fun j => Subtype.ext ((fn0_function_l k ((pool _).mp (hg j)).1).1.2 i (y j).val (ρ.bound j).val (v j) (e j)))).mp sat
  · exact fun sat => ⟨ρ.bound,e,(Formula.closed_env_l _ cp (ρ := ρ)
      (η := ⟨ρ.bound,fun _ => Classical.choice N.nonempty⟩) rfl).mp sat⟩

omit proj kp old in
include ax in
theoremₛ Dj_sigma_pool_d.table_pick_l (sk : M.MemberSubset κ X) :
    Dj_table_uniform_d k low κ G := by
  intro n h hg φ hp cp all
  let V (x : Fin (n+1) → B) := Formula.satisfies
    (⟨x,fun _ => Classical.choice N.nonempty⟩ : Env N (n+1)) φ
  have q : Dj_query_d N V := ⟨n+1,φ,Sum.inl,hp,cp,fun _ => Iff.rfl⟩
  let σ : Fin (n+1) → Fin (2+n) := Fin.cases (Fin.castAdd n (0 : Fin 2)) (Fin.natAdd 2)
  obtain ⟨T,r,run⟩ := pool.amen_values_l Z hw oa lx low am h hg (fun _ => (1 : Fin 2))
    (P := fun x y => V (Fin.cases (x 0) y)) ((q.rename_l σ).iff_l fun _ =>
      Iff.of_eq (congrArg V (funext (Fin.cases rfl (fun _ => rfl)))))
  let U (x y : B) := T (Fin.cases y (fun _ => x))
  have t : Dj_query_d N (n := 2) (fun z => U (z 1) (z 0)) :=
    r.iff_l fun _ => Iff.of_eq (congrArg T (funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  obtain_dep ⟨g,gg,sel⟩ := pool.amen_witness_l Z hw oa lx low am ax sk (P := U) t (by
    intro x hx
    obtain ⟨ρ,e,y,sat⟩ := all _ hx
    exact ⟨y,(run _ (fun _ => hx)).mpr ⟨ρ.bound,e,(Formula.closed_env_l _ cp (ρ := ρ.push y)
      (η := ⟨Fin.cases y ρ.bound,fun _ => Classical.choice N.nonempty⟩)
      (funext (Fin.cases rfl (fun _ => rfl)))).mp sat⟩⟩)
  refine ⟨g,gg,fun i ik => ?_⟩
  obtain_dep ⟨z,zx,iz⟩ := ((pool _).mp gg).1.2.1 i ik
  let x : B := ⟨i,sk i ik⟩
  let u : B := ⟨z,zx⟩
  obtain_dep ⟨y,iy,sat⟩ := (run (Fin.cases (n := 1) (motive := fun _ => B) u
    (fun _ => x)) (fun _ => ik)).mp (sel x u iz)
  exact ⟨⟨Fin.cases u y,fun _ => Classical.choice N.nonempty⟩,Fin.cases iz iy,sat⟩

include ke le ll inc cx cp kx ax cc f stock in
theoremₛ Dj_named_pool_d.table_access_l :
    Dj_table_trace_d k high κ L U ∧ Dj_table_uniform_d k high κ U := by
  refine ⟨?_,stock.predicate_l Z hw oa lx am cx cp kx ax cc f pool⟩
  intro n h hu φ hp cp₀
  let V (y : Fin n → W) := Formula.satisfies (⟨y,fun _ => Classical.choice H.nonempty⟩ : Env H n) φ
  have q : Dj_query_d H V := ⟨n,φ,Sum.inl,hp,cp₀,fun _ => Iff.rfl⟩
  obtain_dep ⟨J,jl,jk,t⟩ := stock.truth_l Z hw oa lx am f pool ke le ll inc proj kp old h hu q
  exact ⟨J,jl,jk,fun i ik ρ e => (t i ik ρ.bound e).trans (Formula.closed_env_l _ cp₀ rfl)⟩

end YesMetaZFC.SetTheory.InnerModel
