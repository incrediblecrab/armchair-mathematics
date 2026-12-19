```python
from pathlib import Path
from fractions import Fraction
from shutil import which
import subprocess
import sys

def small_table(name, generators, expected_order):
    def compose(p, q):
        return tuple(p[x] for x in q)

    one = tuple(range(len(generators[0])))
    elements, index = [one], {one: 0}
    for p in elements:
        for g in generators:
            q = compose(p, g)
            if q not in index:
                index[q] = len(elements)
                elements.append(q)
    N = len(elements)
    assert N == expected_order
    mul = [[index[compose(p, q)] for q in elements] for p in elements]
    inv = [r.index(0) for r in mul]
    conj = [[mul[mul[g][x]][inv[g]] for x in range(N)] for g in range(N)]

    def closure(gs):
        queue, seen = [0], {0}
        for h in queue:
            for g in gs:
                x = mul[h][g]
                if x not in seen:
                    seen.add(x)
                    queue.append(x)
        return frozenset(seen)

    trivial = frozenset([0])
    classes = [(trivial, (), {trivial})]
    known = {trivial}
    for H, gens, _ in classes:
        for g in range(1, N):
            if g in H:
                continue
            ext = gens + (g,)
            K = closure(ext)
            if K not in known:
                orbit = {frozenset(c[x] for x in K) for c in conj}
                known.update(orbit)
                classes.append((K, ext, orbit))
    classes.sort(key=lambda t: (len(t[0]), sorted(t[0])))
    M, counts = [], []
    for i, (H, _, orbit) in enumerate(classes):
        multiplicity, rem = divmod(N, len(H) * len(orbit))
        assert not rem
        row = [multiplicity * sum(J <= K for K in orbit) for J, _, _ in classes]
        assert row[0] == N // len(H) and row[i] > 0 and not any(row[i+1:])
        count, rem = divmod(N - sum(a*b for a, b in zip(row, counts)), row[i])
        assert not rem and count >= 0
        counts.append(count)
        M.append(row)
    owner = {K: i for i, (_, _, orbit) in enumerate(classes) for K in orbit}
    direct = [0] * len(classes)
    for x in range(N):
        direct[owner[closure((x,))]] += 1
    assert counts == direct and sum(counts) == N
    maxima = [i for i in range(len(M)-1)
              if not any(row[i] for row in M[i+1:-1])]
    result = sorted((M[i][0], Fraction(sum(a for a, m in zip(counts, M[i]) if m == 0), N))
                    for i in maxima)
    if name == "A5":
        assert (5, Fraction(2, 5)) in result
    print("RECONSTRUCTED", name, "subgroup classes", len(M), "maximal rows", len(maxima),
          "degree:delta", ", ".join(f"{d}:{v}" for d, v in result), flush=True)

small_table("A5", [(1, 2, 0, 3, 4), (1, 2, 3, 4, 0)], 60)
small_table("PSL3(2)", [tuple(((x << 1) & 7) | (x >> 2) for x in range(8)),
                         tuple(x ^ ((x >> 1) & 1) for x in range(8))], 168)

gap = which("gap")
print("GAP executable:", gap, flush=True)
if gap:
    program = r'''
if LoadPackage("tomlib") = fail then
  Print("NO TOMLIB\n");
else
  ids := Set(AllLibTomNames());;
  Print("CATALOGUE identifiers ",Length(ids),"\n");
  seen := [];; results := [];; nsimple := 0;;
  scan := function(id)
    local t,key,s,m,n,i,j,d,N,a,v,mx,deg,delta;
    t := TableOfMarks(id);
    if t=fail then Error("unreadable table: ",id); fi;
    key := Identifier(t);
    if key in seen then return; fi;
    AddSet(seen,key);
    s := SubsTom(t); m := MarksTom(t); n := Length(s);
    if n < 3 then return; fi;
    for i in [2..n-1] do
      # Normal iff H_i fixes every coset in its own coset action.
      if m[i][Position(s[i],i)] = m[i][Position(s[i],1)] then return; fi;
    od;
    nsimple := nsimple+1;
    N := m[1][1]; a := List([1..n],i->0); mx := List([1..n],i->i<n);
    for i in [1..n] do
      if Maximum(s[i])<>i then Error("not lower triangular: ",id); fi;
      d := m[i][Position(s[i],i)];
      v := N - m[i]*a{s[i]};
      if v<0 or v mod d<>0 then Error("invalid generator count: ",id); fi;
      a[i] := QuoInt(v,d);
      if i<n then
        for j in s[i] do if j<>i then mx[j]:=false; fi; od;
      fi;
    od;
    if Sum(a)<>N then Error("mass mismatch: ",id); fi;
    for i in Positions(mx,true) do
      deg := m[i][Position(s[i],1)];
      delta := (N-Sum(a{s[i]}))/N;
      if N=60 and deg=5 and delta<>2/5 then Error("A5 orientation"); fi;
      Add(results,[delta,key,i,deg]);
      if 325*delta < 89 then Print("STRICT ",[delta,key,i,deg],"\n"); fi;
    od;
    Print("TABLE ",key," classes ",n," maximal rows ",Number(mx,x->x),"\n");
  end;;
  for id in ids do scan(id); od;
  Sort(results);
  Print("FINISHED distinct tables ",Length(seen)," nonabelian simple ",nsimple,
        " maximal rows ",Length(results),"\n");
  if Length(results)>0 then
    Print("MINIMIZERS [delta,table,row,degree] ",
          Filtered(results,r->r[1]=results[1][1]),"\n");
    Print("SMALLEST ROWS ",results{[1..Minimum(12,Length(results))]},"\n");
    Print("STRICT COUNT ",Number(results,r->325*r[1]<89),"\n");
  fi;
fi;
QUIT;
'''
    try:
        p = subprocess.run([gap, "-q", "-T", "-b"], input=program, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=245)
        print(p.stdout, "GAP exit:", p.returncode)
    except subprocess.TimeoutExpired as e:
        out = e.stdout or b""
        print(out.decode() if isinstance(out, bytes) else out)
        print("CATALOGUE TIMEOUT: incomplete")
for root in {Path.cwd(), Path(sys.prefix) / "share/gap/pkg", Path("/usr/share/gap/pkg"),
             Path("/usr/local/share/gap/pkg"), Path("/opt/homebrew/share/gap/pkg"),
             Path("/var/cache/apt/archives")}:
    if root.is_dir():
        for p in root.iterdir():
            if "tomlib" in p.name.lower() or p.name.lower().startswith("gap-tom"):
                print("LOCAL TOMLIB DATA:", p)
```
