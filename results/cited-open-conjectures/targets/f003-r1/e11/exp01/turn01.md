```python
import shutil
import subprocess
from collections import Counter
from pathlib import Path

gap = shutil.which("gap")
if gap:
    src = r'''
SizeScreen([4096,24]);;
if LoadPackage("ctbllib") = fail then
  Print("NO_CTBL\n");
  QUIT_GAP(1);
fi;
scan := function(t,idx)
  local nm,ord,sz,lab,inn,lin,pm,irr,ids,i,n,pow,s,r,w,counts,
        cache,k,h,hit,p,targets,vals,b,m,j,details;
  nm:=Identifier(t); ord:=OrdersClassRepresentatives(t);
  sz:=SizesConjugacyClasses(t); lab:=ClassNames(t); irr:=Irr(t);
  if idx=1 then inn:=[1..Length(ord)];
  else
    lin:=Filtered(irr,x->x[1]=1 and ForAny(x,v->v<>1));
    if Length(lin)<>1 then Error("quotient character missing"); fi;
    inn:=Filtered([1..Length(ord)],j->lin[1][j]=1);
    if 2*Sum(sz{inn})<>Size(t) then Error("wrong inner mask"); fi;
  fi;
  if idx=1 then ids:=Difference(inn,[1]);
  else ids:=Difference([1..Length(ord)],inn); fi;
  pm:=List([1..Maximum(ord)],e->PowerMap(t,e));
  if not ForAll(pm,v->IsList(v) and ForAll(v,IsInt)) then
    Error("inexact power map");
  fi;
  counts:=[0,0,0,0,0,0]; details:=[];
  for i in ids do
    n:=ord[i]; pow:=List([1..n-1],r->pm[r][i]);
    w:=fail;
    for s in [1..n-1] do
      for r in [s+1..n-1] do
        if pow[r]=pow[s] then w:=[s,r]; break; fi;
      od;
      if w<>fail then break; fi;
    od;
    if w<>fail then
      if w[1]=1 then counts[1]:=counts[1]+1;
      else counts[2]:=counts[2]+1; fi;
      continue;
    fi;
    cache:=[];
    k:=function(h)
      local v;
      if not IsBound(cache[h]) then
        v:=sz[i]^2/Size(t)*Sum(irr,x->
           x[i]*ComplexConjugate(x[i])*ComplexConjugate(x[h])/x[1]);
        if not IsInt(v) or v<0 then Error("invalid coefficient"); fi;
        cache[h]:=v;
      fi;
      return cache[h];
    end;
    if k(1)<>sz[i] then Error("identity normalization"); fi;
    hit:=false;
    for r in [1..n-1] do
      h:=pow[r];
      if h in inn and k(h)>0 then
        Add(details,[lab[i],"power",r,lab[h],k(h)]);
        counts[3]:=counts[3]+1; hit:=true; break;
      fi;
    od;
    if hit then continue; fi;
    for p in Set(FactorsInt(Size(t)/(idx*sz[i]))) do
      if p=1 then continue; fi;
      targets:=Filtered(inn,j->ord[j]=p);
      if Length(targets)=0 then Error("missing prime class"); fi;
      vals:=List(targets,k);
      if Minimum(vals)>0 then
        Add(details,[lab[i],"Cauchy",p,lab{targets},vals]);
        counts[4]:=counts[4]+1; hit:=true; break;
      fi;
    od;
    if hit then continue; fi;
    for b in [2..Length(ord)] do
      m:=PositionProperty([1..ord[b]-1],r->pm[r][b]=i);
      if m=fail then continue; fi;
      for r in [1..ord[b]-1] do
        h:=pm[r][b];
        if h in inn and k(h)>0 then
          Add(details,[lab[i],"root",lab[b],m,r,lab[h],k(h)]);
          counts[5]:=counts[5]+1; hit:=true; break;
        fi;
      od;
      if hit then break; fi;
    od;
    if not hit then
      counts[6]:=counts[6]+1; Add(details,[lab[i],"UNRESOLVED"]);
    fi;
  od;
  Print("TABLE ",nm," ",counts,"\n");
  for w in details do Print("CERT ",nm," ",w,"\n"); od;
end;;
names:=["M11","M12","M22","M23","M24","J1","J2","J3","J4",
 "HS","McL","He","Ru","Suz","ON","Co1","Co2","Co3","Fi22","Fi23",
 "Fi24'","HN","Ly","Th","B","M"];;
outs:=["M12","M22","J2","J3","HS","McL","He","Suz","ON","Fi22",
 "Fi24'","HN"];;
Print("columns: conjugate-generator, conjugate-proper-powers, coefficient-power, Cauchy, root, unresolved\n");
for nm in names do
  t:=CharacterTable(nm);
  if t=fail then Print("UNAVAILABLE ",nm,"\n"); else scan(t,1); fi;
  if nm in outs then
    an:=Concatenation(nm,".2"); a:=CharacterTable(an);
    if a=fail and nm="Fi24'" then a:=CharacterTable("Fi24"); fi;
    if a=fail then Print("UNAVAILABLE ",an,"\n");
    elif t<>fail and Size(a)<>2*Size(t) then Error("wrong outer table");
    else scan(a,2); fi;
  fi;
od;
Print("SCAN_COMPLETE\n");
QUIT_GAP(0);
'''
    try:
        proc = subprocess.run([gap, "-q", "-b"], input=src, text=True,
                              capture_output=True, timeout=240)
        print(proc.stdout)
        if proc.stderr:
            print("GAP diagnostics:", proc.stderr[:2400])
        complete = "SCAN_COMPLETE" in proc.stdout and not proc.stderr.strip() and proc.returncode == 0
    except subprocess.TimeoutExpired as e:
        print((e.stdout or b"").decode() if isinstance(e.stdout, bytes) else e.stdout)
        print("GAP time limit")
        complete = False
else:
    complete = False
    print("GAP not on PATH. Local table-data probes:",
          [str(p) for p in (Path("/usr/share/gap/pkg/ctbllib"),
                            Path("/usr/share/gap/pkg/CtblLib"),
                            Path("/usr/local/share/gap/pkg/ctbllib"),
                            *Path(".").glob("*ctbl*")) if p.exists()])

if not complete:
    # Independent exact M11 computation, without a character-table dependency.
    N = 11
    one = bytes(range(N))
    def cycles(*cs):
        a = list(one)
        for c in cs:
            for x, y in zip(c, c[1:] + c[:1]):
                a[x-1] = y-1
        return bytes(a)
    def inv(a):
        b = bytearray(N)
        for i, j in enumerate(a):
            b[j] = i
        return bytes(b)
    def tab(a):
        return bytes.maketrans(one, a)
    gens = (cycles(tuple(range(1,12))), cycles((3,7,11,8),(4,10,5,6)))
    gt = list(map(tab, gens))
    G = {one}
    todo = [one]
    while todo:
        a = todo.pop()
        for g in gt:
            b = a.translate(g)
            if b not in G:
                G.add(b)
                todo.append(b)
    assert len(G) == 7920
    tx = {a: tab(a) for a in G}
    def mul(a,b):
        return b.translate(tx[a])
    def powers(a):
        v = [one]
        b = a
        while b != one:
            v.append(b)
            b = mul(a,b)
        return v
    gg = [(g,inv(g)) for g in gens]
    def orbit(a):
        seen, todo = {a}, [a]
        while todo:
            b = todo.pop()
            for g, gi in gg:
                c = mul(g,mul(b,gi))
                if c not in seen:
                    seen.add(c)
                    todo.append(c)
        return seen
    unseen = G.copy()
    classes = []
    while unseen:
        a = min(unseen)
        C = orbit(a)
        classes.append((len(powers(a)),a,C))
        unseen -= C
    classes.sort(key=lambda t:(t[0],t[1]))
    tally = Counter()
    which = {}
    labels = []
    for n,a,C in classes:
        label = f"{n}{chr(65+tally[n])}"
        tally[n] += 1
        labels.append(label)
        which.update(dict.fromkeys(C,label))
    print("M11 local class letters ordered by lexicographically least zero-based image tuple.")
    for (n,a,C),label in zip(classes,labels):
        if n == 1:
            continue
        v = powers(a)
        H = [h for h in G if mul(a,h)==mul(h,a)]
        assert len(H)*len(C)==len(G)
        w = next(((s,r) for s in range(1,n) for r in range(s+1,n)
                  if which[v[s]]==which[v[r]]),None)
        K = {}
        def coeff(h):
            tag = which[h]
            if tag not in K:
                K[tag] = sum(mul(c,h) in C for c in C)
            return K[tag]
        assert coeff(one)==len(C)
        choices = [(f"a^{r}",v[r]) for r in range(1,n)]
        choices += [("centralizes",h) for h in sorted(H) if h!=one]
        cert = next(((why,which[h],coeff(h),tuple(x+1 for x in h))
                     for why,h in choices if coeff(h)>0),None)
        print("M11",label,"alpha",tuple(x+1 for x in a),"class size",len(C),
              "conjugate exponents",w,"(source,h class,k,h) =",cert)
```
