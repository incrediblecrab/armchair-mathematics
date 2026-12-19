```python
from pathlib import Path
import shutil
import subprocess

gap = shutil.which("gap") or shutil.which("gap.sh")
sage = shutil.which("sage")
cmd = [gap] if gap else ([sage, "-gap"] if sage else None)

if cmd is None:
    print("No GAP or Sage executable on PATH. Checking for offline character-table data.")
    for base in map(Path, (".", "/usr/share/gap", "/usr/local/share/gap",
                           "/opt/homebrew/share/gap", "/usr/share/sagemath",
                           "/var/cache/apt/archives")):
        if base.is_dir():
            for pattern in ("**/ctospora.tbl*", "**/ctprimar.tbl*", "**/ctbllib*",
                            "**/gap-character-tables*.deb", "**/gap-core*.deb",
                            "**/J3.json", "**/Fi23.json", "**/Ru.json", "**/J4.json"):
                for p in base.glob(pattern):
                    print(p)
else:
    program = r'''
SizeScreen([4096,24]);;
if LoadPackage("ctbllib") = fail then
    Print("MISSING: GAP Character Table Library\n");
    QUIT_GAP(1);
fi;

ScanTable := function(name, p, outer)
    local t, ord, ix, labels, irr, size, cs, pm, lin, c, d, a, b, h,
          roots, targets, powers, wt, k, seen, ledger, hit, count, hits,
          q, recd, n, fusion, outerok;
    t := CharacterTable(name);
    if t = fail then Print("MISSING TABLE ",name,"\n"); return; fi;
    ord := OrdersClassRepresentatives(t);
    ix := [1..Length(ord)];
    labels := ClassNames(t);
    irr := Irr(t);
    size := Size(t);
    cs := SizesConjugacyClasses(t);
    pm := List([1..Maximum(ord)], a -> PowerMap(t,a));
    if not ForAll(pm, m -> IsList(m) and ForAll(m,IsInt)) then
        Error("incomplete or ambiguous power map");
    fi;
    lin := fail;
    if outer then
        lin := First(irr, q -> q[1]=1 and ForAny(ix,i -> q[i]=-1));
        if lin=fail then Error("missing index-two quotient character"); fi;
    fi;
    count := 0; hits := 0;
    for c in ix do
        outerok := not outer or lin[c]=-1;
        if outerok and Set(FactorsInt(ord[c])) = [2,p] then
            count := count+1;
            n := ord[c];
            powers := List([1..n],a -> pm[a][c]);
            fusion := Length(Set(powers)) < n;
            wt := List(irr,q -> q[c]*ComplexConjugate(q[c])/q[1]);
            k := h -> cs[c]^2/size * Sum([1..Length(irr)],
                      i -> wt[i]*ComplexConjugate(irr[i][h]));
            if k(1)<>cs[c] then Error("identity normalization failed"); fi;

            # D=C first; retain the least exponent a mapping each D to C.
            roots := [];
            targets := [];
            seen := [];
            for d in Concatenation([c],Filtered(ix,i -> i<>c)) do
                a := First([1..ord[d]-1],i -> pm[i][d]=c);
                if a<>fail then
                    Add(roots,[labels[d],a]);
                    for b in [1..ord[d]-1] do
                        h := pm[b][d];
                        if h=1 then Error("unexpected identity target"); fi;
                        if not h in seen then
                            Add(seen,h);
                            Add(targets,[d,a,b,h]);
                        fi;
                    od;
                fi;
            od;
            hit := false;
            ledger := [];
            for recd in targets do
                d := recd[1]; a := recd[2]; b := recd[3]; h := recd[4];
                q := k(h);
                if not IsInt(q) or q<0 or q>cs[c] then
                    Error("invalid pair count");
                fi;
                Add(ledger,[labels[h],q]);
                if q>0 and not hit then
                    Print("HIT ",[name,labels[c],labels[d],a,b,labels[h],q],
                          " class_size=",cs[c]," distinct_power_fusion=",fusion,"\n");
                    hits := hits+1; hit := true;
                fi;
            od;
            if not hit then
                Print("SURVIVOR ",name," ",labels[c]," roots(D,a)=",roots,
                      " targets(h,k)=",ledger," distinct_power_fusion=",fusion,"\n");
            fi;
        fi;
    od;
    Print("TOTAL ",name," tested=",count," hits=",hits," survivors=",count-hits,"\n");
end;;
ScanTable("J3",3,false);
ScanTable("J3.2",3,true);
ScanTable("Fi23",3,false);
ScanTable("J4",11,false);
ScanTable("Ru",5,false);
QUIT;
'''
    result = subprocess.run(cmd + ["-q", "-b", "-r"], input=program,
                            text=True, capture_output=True, timeout=250)
    print(result.stdout)
    if result.stderr or result.returncode:
        print("exit:", result.returncode, result.stderr)
```
