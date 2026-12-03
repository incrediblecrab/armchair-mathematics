```python
import shutil
import subprocess
from pathlib import Path

gap = shutil.which("gap")
sage = shutil.which("sage") if not gap else None
program = r'''
SizeScreen([4096,40]);;
ScanTable := function(name,outer)
  local t,o,cn,s,irr,lin,pm,i,n,units,z,k,l,d,j,v,N,marks,hit,
        fused,total,pending,latin,src,h,f,a,K,done;
  t:=CharacterTable(name);
  if t=fail then Print("NO_TABLE ",name,"\n"); return; fi;
  o:=OrdersClassRepresentatives(t); cn:=ClassNames(t);
  s:=SizesConjugacyClasses(t); irr:=Irr(t);
  lin:=Filtered(irr,x->x[1]=1);
  pm:=List([1..Maximum(o)],k->PowerMap(t,k));
  total:=0; fused:=0; pending:=0; latin:=0;
  Print("TABLE ",name," outerOnly=",outer," order=",Size(t)," D_order=",cn,"\n");
  for i in [2..Length(o)] do
    n:=o[i];
    if IsPrimeInt(n) or (outer and not ForAny(lin,x->x[i]=-1)) then continue; fi;
    total:=total+1;
    units:=Filtered([2..n-1],k->GcdInt(k,n)=1 and pm[k][i]=i);
    if Length(units)>0 then
      fused:=fused+1;
      Print("POWER ",cn[i]," exponent=",units[1],"\n");
      continue;
    fi;
    v:=List(irr,x->x[i]*ComplexConjugate(x[i])/x[1]);
    N:=List([1..Length(o)],d->s[i]^2/Size(t)*
           Sum([1..Length(irr)],j->v[j]*ComplexConjugate(irr[j][d])));
    if N[1]<>s[i] or Sum([1..Length(o)],j->N[j]*s[j])<>s[i]^2
       or not ForAll(N,x->IsInt(x) and x>=0) then Error("bad N"); fi;
    marks:=[]; hit:=fail;
    for z in [2..Length(o)] do
      k:=First([1..o[z]-1],k->pm[k][z]=i);
      if k=fail then continue; fi;
      for l in [1..o[z]-1] do
        d:=pm[l][z];
        AddSet(marks,d);
        if N[d]>0 and hit=fail then hit:=[cn[z],k,l,cn[d],N[d]]; fi;
      od;
    od;
    Print("SCREEN ",cn[i]," N=",N," marked=",cn{marks},
          " witness[z,k,l,D,N_D]=",hit,"\n");
    if hit<>fail then continue; fi;
    done:=false;
    if Size(t)/s[i]=n then
      K:=Sum([1..n-1],k->N[pm[k][i]]);
      Print("CYCLIC_H ",cn[i]," K=",K,"\n");
      done:=true;
    elif IsBoundGlobal("NamesOfFusionSources") then
      for src in NamesOfFusionSources(t) do
        h:=CharacterTable(src);
        if h=fail or Size(h)*s[i]<>Size(t) then continue; fi;
        f:=GetFusionMap(h,t);
        if f=fail then continue; fi;
        a:=First([1..Length(f)],j->f[j]=i and SizesConjugacyClasses(h)[j]=1);
        if a=fail then continue; fi;
        K:=Sum([2..Length(f)],j->SizesConjugacyClasses(h)[j]*N[f[j]]);
        Print("FUSED_H ",cn[i]," H=",src," central_class=",a,
              " fusion=",f," K=",K,"\n");
        done:=true; break;
      od;
    fi;
    if not done then
      pending:=pending+1; Print("NEEDS_H ",cn[i],"\n");
    elif K=0 then
      latin:=latin+1; Print("LATIN ",name," ",cn[i],"\n");
    fi;
  od;
  Print("TOTAL ",name," composite=",total," unit_fused=",fused,
        " unresolved=",pending," latin=",latin,"\n");
end;;
if LoadPackage("ctbllib")<>fail then
  for nm in ["J2","J3","HS","McL"] do
    ScanTable(nm,false); ScanTable(Concatenation(nm,".2"),true);
  od;
  Print("TABLE_SCAN_COMPLETE\n");
fi;
QUIT;
'''
complete = False
if gap or sage:
    cmd = [gap, "-q", "-b"] if gap else [sage, "-gap", "-q", "-b"]
    run = subprocess.run(cmd, input=program, text=True, capture_output=True,
                         timeout=210)
    print(run.stdout, end="")
    if run.stderr:
        print(run.stderr[-2000:])
    complete = "TABLE_SCAN_COMPLETE" in run.stdout and "NO_TABLE" not in run.stdout

if not complete:
    # Offline fallback: construct two of the target automorphism groups without
    # an ATLAS download. Print certified generators for subsequent class tests.
    import random
    from collections import Counter
    from sympy.combinatorics import Permutation, PermutationGroup

    for p in (Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
              Path("/opt/homebrew/share/gap/pkg"), Path.cwd()):
        if p.is_dir():
            for pattern in ("ctbllib*", "CTblLib*", "ctospora.tbl*"):
                for q in p.glob(pattern):
                    print("LOCAL_TABLE_RESOURCE", q)

    words = [0]
    for i in range(12):
        words += [x ^ (0xAE3 << i) for x in words]
    octads = [x | ((x.bit_count() & 1) << 23) for x in words
              if x.bit_count() in (7, 8)]
    assert len(set(octads)) == 759
    heptads = sorted(x ^ (1 << 23) for x in octads if x >> 23)
    through = [x for x in heptads if x & 1]
    away = [x for x in heptads if not x & 1]
    assert (len(through), len(away)) == (77, 176)

    def graph(name):
        pts = [1 << i for i in range(1, 23)]
        if name == "HS":
            vertices = [(0, 0)] + [(1, x) for x in pts] + [(2, x) for x in through]
            def edge(i, x, j, y):
                if i == 0: return j == 1
                if i == 1: return j == 2 and bool(x & y)
                return (x & y) == 1
            params = (22, 0, 6)
        else:
            vertices = ([(1, x) for x in pts] + [(2, x) for x in through]
                        + [(3, x) for x in away])
            def edge(i, x, j, y):
                if i == 1:
                    return (j == 2 and not x & y) or (j == 3 and bool(x & y))
                return (x & y).bit_count() == (1 if i == j else 3)
            params = (112, 30, 56)
        A = [0] * len(vertices)
        for v, (j, y) in enumerate(vertices):
            for u, (i, x) in enumerate(vertices[:v]):
                if edge(i, x, j, y):
                    A[u] |= 1 << v
                    A[v] |= 1 << u
        k, lam, mu = params
        assert all(a.bit_count() == k for a in A)
        assert all((A[u] & A[v]).bit_count() == (lam if A[u] >> v & 1 else mu)
                   for u in range(len(A)) for v in range(u))
        return A

    def automorphism(A, rng):
        n = len(A)
        def search(cells, fixed):
            if not cells:
                g = [0] * n
                for a, b in fixed:
                    g[a] = b
                if all(((A[a] >> c) ^ (A[b] >> d)) & 1 == 0
                       for a, b in fixed for c, d in fixed):
                    return g
                return None
            idx = min(range(len(cells)), key=lambda j: cells[j][0].bit_count())
            s, t = cells[idx]
            a = (s & -s).bit_length() - 1
            choices = []
            while t:
                bit = t & -t
                t ^= bit
                choices.append(bit.bit_length() - 1)
            rng.shuffle(choices)
            for b in choices:
                ss, tt = cells[idx]
                rest = cells[:idx] + cells[idx+1:]
                if ss != 1 << a:
                    rest.append((ss ^ (1 << a), tt ^ (1 << b)))
                queue = [(a, b)]
                added = []
                while queue:
                    x, y = queue.pop()
                    if any(((A[x] >> u) ^ (A[y] >> v)) & 1 for u, v in added):
                        break
                    added.append((x, y))
                    new = []
                    for s0, t0 in rest:
                        s1, t1 = s0 & A[x], t0 & A[y]
                        if s1.bit_count() != t1.bit_count():
                            break
                        for l, r in ((s1, t1), (s0 ^ s1, t0 ^ t1)):
                            if not l: continue
                            if l & (l-1): new.append((l, r))
                            else: queue.append((l.bit_length()-1, r.bit_length()-1))
                    else:
                        rest = new
                        continue
                    break
                else:
                    g = search(rest, fixed + added)
                    if g is not None:
                        return g
            return None
        return search([((1 << n)-1, (1 << n)-1)], [])

    for name, order in (("HS", 44352000), ("McL", 898128000)):
        A = graph(name)
        rng = random.Random(622)
        gens = []
        print("GRAPH", name, "degree", len(A), flush=True)
        for attempt in range(16):
            p = Permutation(automorphism(A, rng))
            if gens and G.contains(p): continue
            gens.append(p)
            G = PermutationGroup(gens)
            size = G.order()
            print("GEN", name, "generated_order", size,
                  "cycles", p.cyclic_form, flush=True)
            if size == 2 * order: break
        assert G.order() == 2 * order
        # A cycle type is only a sieve: do not infer conjugacy from it.
        x = Permutation(list(range(len(A))))
        seen = Counter()
        for _ in range(600):
            x = x * rng.choice(gens)
            n = int(x.order())
            if n > 3 and any(n % d == 0 for d in range(2, int(n**0.5)+1)):
                seen[n] += 1
        print("SAMPLED_COMPOSITE_ORDERS", name, sorted(seen.items()), flush=True)
```
