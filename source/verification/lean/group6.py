"""Astra, S.A.I.L., 30 December 2026. Split Claude's full width-6 source by orders."""
from pathlib import Path
import re
src=Path("AllSix.txt").read_text()
rows=src.split("Tree) := [")[1].split("]\ntheorem tab6_ok")[0].split(",\n")
assert len(rows)==720
blocks=[]
preamble='set_option maxRecDepth 20000\nset_option maxHeartbeats 0\nnamespace Three\n'
start=0
while start<len(rows):
    end=start
    w=0
    while end<len(rows) and end-start<60 and w+rows[end].count(".leaf")<=235:
        w+=rows[end].count(".leaf")
        end+=1
    assert end>start
    name=f'B6x{len(blocks):02}'
    blocks.append(name)
    print(name,start,end,w)
    txt="import Cover\n"+preamble+f"def {name} : List (List Nat × Tree) := ["+",\n".join(rows[start:end])+"]\n"
    txt+=f"""theorem {name}_ok : {name}.all (fun p => check 6 (cast p.1) 6 [] p.2) = true := by decide +kernel
#print axioms {name}_ok
end Three
"""
    Path(name+'.lean').write_text(txt)
    start=end
txt='import FiveRanks\n'+''.join('import '+b+'\n' for b in blocks)+preamble
txt+='def table6 : List (List Nat × Tree) := '+' ++ '.join(blocks)+'\n'
txt+='''theorem orders6 : table6.map Prod.fst = perms (orders 6) := by decide +kernel
theorem all6 : tableOK 6 table6 = true := by
  unfold tableOK
  rw [Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨orders6,?_⟩
  unfold table6
  simp only [List.all_append, '''+', '.join(b+'_ok' for b in blocks)+''', Bool.and_true]

theorem factI_6 : LocalFact 6 := table_sound all6

theorem throughSix : Through 6 := by
  intro q h h'
  by_cases e : q = 6
  · subst q; exact factI_6
  · exact throughFive q h (by omega)

theorem sixRanks {T : Type} {s : List T} {x v w f r : T → Int}
    (h : Times s x v w f) (win : RankWindow s v r 6) : Scheduled s f :=
  rankSchedule throughSix h win

theorem sevenFromLast (last : LocalFact 7) {T : Type} {s : List T} {x v w f r : T → Int}
    (h : Times s x v w f) (win : RankWindow s v r 7) : Scheduled s f := by
  apply rankSchedule _ h win
  intro q hq h7
  by_cases e : q = 7
  · subst q; exact last
  · exact throughSix q hq (by omega)
#print axioms orders6
#print axioms factI_6
#print axioms sixRanks
#print axioms sevenFromLast
end Three
'''
Path('SixRanks.lean').write_text(txt)
