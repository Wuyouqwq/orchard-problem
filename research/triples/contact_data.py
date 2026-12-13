"""Render and verify the two short price tables in the Lean input."""
import argparse
from pathlib import Path
from check_contact_caps import keys, prices, read

SOURCE = Path(__file__).with_name("orchard_contact_data.lean")


def render():
    caps=prices()
    paid=read("contact_dual.csv")
    if [(m,t) for m,t,*_ in paid] != [(m,t) for m in range(120,128) for t in range(5-m%2)]:
        raise ArithmeticError("coverage of models in the joint table")
    def table(key):
        return "["+",".join(f"({p},{v})" for p,v in sorted(caps[key].items()))+"]"
    def phase(z):
        if len(z)!=5:
            raise ArithmeticError(z)
        return "⟨"+",".join(map(str,z))+"⟩"
    rows=[]
    for m,t,l,*q in paid:
        a,b=keys(m,t)
        rows.append(f"  ⟨{m},{t},{l},{phase(q[:5])},{phase(q[5:-1])},{q[-1]},\n"+
                    f"    {table(a)}, {table(b)}⟩")
    return ("import triples.orchard_contact_test\n\n"
            "/- Generated from contact_caps.csv and contact_dual.csv by contact_data.py. -/\n"
            "namespace OrchardCompare\n\ndef rows : List Row := [\n"+
            ",\n".join(rows)+"\n]\n\nend OrchardCompare\n")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    if p.parse_args().write:
        SOURCE.write_text(render(),encoding="utf-8",newline="\n")
    if SOURCE.read_text(encoding="utf-8")!=render():
        raise ArithmeticError("regenerate with contact_data.py --write")
    print("PASS all 36 dual rows and their class prices match the Lean input")
