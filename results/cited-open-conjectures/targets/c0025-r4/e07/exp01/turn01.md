```python
from collections import Counter
from fractions import Fraction
from shutil import which
import subprocess

N = 3265920
gap = which("gap")
complete = False
if gap:
    program = r'''
if LoadPackage("ctbllib") <> fail then
  t := CharacterTable("U4(3)");;
  if t <> fail then
    sz := SizesConjugacyClasses(t);;
    ord := OrdersClassRepresentatives(t);;
    Print("Ambient (order,size): ", List([1..Length(sz)],i->[ord[i],sz[i]]), "\n");
    if HasMaxes(t) then
      names := Maxes(t);;
      Print("ATLAS maximal rows: ",names,"\n");
      done := true;;
      for k in [1..Length(names)] do
        h := CharacterTable(names[k]);;
        f := fail;;
        if h <> fail then f := GetFusionMap(h,t); fi;
        if IsList(f) and ForAll(f,IsInt) then
          miss := Difference([1..Length(sz)],Set(f));;
          d := Sum(sz{miss});;
          Print("fusion row ",k," ",names[k]," degree=",Size(t)/Size(h),
                " D=",d," missed=",List(miss,i->[i,ord[i],sz[i]]),"\n");
        else
          done := false;;
          Print("no unique stored fusion: ",k," ",names[k],"\n");
        fi;
      od;
      if done then Print("ALL_FUSION_ROWS\n"); fi;
    fi;
  fi;
fi;
QUIT;
'''
    def run_gap(program, limit):
        try:
            p = subprocess.run([gap, "-q", "-b", "-T"], input=program,
                               text=True, capture_output=True, timeout=limit)
            output = p.stdout + p.stderr
            print(output, flush=True)
            return output
        except subprocess.TimeoutExpired as e:
            print("GAP time limit", e.stdout or "", flush=True)
            return ""
    complete = "ALL_FUSION_ROWS" in run_gap(program, 45)
    if not complete:
        run_gap(r'''
if LoadPackage("tomlib") <> fail then
  m := TableOfMarks("U4(3)");;
  if m <> fail then
    s := SubsTom(m);; a := MarksTom(m);; n := Length(s);;
    idx := List(a,r->r[1]);; N := idx[1];;
    cnt := List([1..n],i->idx[i]/a[i][Position(s[i],i)]);;
    gen := [];;
    for i in [1..n] do
      gen[i] := N/idx[i] - Sum(Filtered([1..Length(s[i])],k->s[i][k]<>i),
          k->cnt[s[i][k]]*a[i][k]*gen[s[i][k]]/idx[i]);;
    od;
    Assert(0,Sum([1..n],i->cnt[i]*gen[i])=N);
    mx := Difference([1..n-1],Union(List([1..n-1],i->Difference(s[i],[i]))));;
    for i in mx do
      miss := Filtered(Difference([1..n],s[i]),j->gen[j]>0);;
      Print("marks row ",i," degree=",idx[i]," D=",Sum(miss,j->cnt[j]*gen[j]),
            " missed cyclic contributions=",List(miss,j->[N/idx[j],cnt[j]*gen[j]]),"\n");
    od;
    Print("ALL_MARK_ROWS\n");
  fi;
fi;
QUIT;
''', 45)
else:
    print("GAP not on PATH", flush=True)

if not complete:
    # P Omega^-_6(3) = PSU_4(3), on lines in the sum-zero module of S_7.
    import itertools
    import numpy as np
    from sympy.combinatorics import Permutation, PermutationGroup

    lines = []
    for u in itertools.product(range(3), repeat=6):
        x = u + ((-sum(u)) % 3,)
        if next((a for a in x if a), 0) == 1:
            lines.append(x)
    X = np.array(lines, dtype=np.int16)
    norms = (X*X).sum(1) % 3
    assert Counter(map(int,norms)) == {0:112, 1:126, 2:126}
    w = np.array([1,2,0,0,0,0,0], dtype=np.int16)
    v = np.array([1,1,1,1,2,0,0], dtype=np.int16)
    def reflect(Y, root):
        return (Y + (((Y@root)*int(root@root)) % 3)[:,None]*root) % 3
    for norm in (0,1,2):
        Y = X[norms == norm]
        lookup = {tuple(x): i for i,x in enumerate(Y)}
        def perm(Z):
            lead = Z[np.arange(len(Z)), np.argmax(Z != 0, axis=1)]
            return Permutation([lookup[tuple(x)] for x in (Z*lead[:,None]) % 3])
        gens = [perm(Y[:,[1,2,3,4,5,6,0]]), perm(Y[:,[1,2,0,3,4,5,6]]),
                perm(reflect(reflect(Y,w),v))]
        G = PermutationGroup(gens)
        assert G.order() == N and G.is_transitive()
        H = G.stabilizer(0)
        hist = Counter(sum(i == j for i,j in enumerate(p))
                       for p in H.generate_schreier_sims(af=True))
        assert hist[0] == 0 and sum(hist.values())*len(Y) == N
        D = N - len(Y)*sum(Fraction(m,f) for f,m in hist.items())
        assert D.denominator == 1
        print("orthogonal norm", norm, "degree", len(Y), "hist", sorted(hist.items()),
              "D", D, "delta", D/N, "325D-89N", 325*D-89*N, flush=True)
```
