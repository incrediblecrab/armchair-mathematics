```python
from collections import Counter
from fractions import Fraction
from math import gcd, prod
from shutil import which
from subprocess import run, TimeoutExpired
from sympy import divisors, factorint, primerange, totient

# A catalogue-wide audit when TomLib is available. The triangular identity
# sum_j mark[i,j]*weight[j] = |G| determines all generator masses without
# using a character table, a group name filter, or subgroup representatives.
gap_program = r'''
if LoadPackage("tomlib") <> true then Error("TomLib unavailable"); fi;
audit := function()
  local name,t,s,m,n,N,idx,diag,w,i,j,k,v,d,bad,maximal,om,D,r,
        names,groups,ties,viol,near,best,row,actions;
  names:=AllLibTomNames(); groups:=[]; ties:=[]; viol:=[]; near:=[];
  best:=fail; actions:=0;
  for name in names do
    t:=TableOfMarks(name);
    if t=fail then Error("Table load failed: ",name); fi;
    s:=SubsTom(t); m:=MarksTom(t); n:=Length(s);
    idx:=List([1..n],i->m[i][Position(s[i],1)]);
    diag:=List([1..n],i->m[i][Position(s[i],i)]);
    N:=idx[1];
    if N>1 and not IsPrimeInt(N) and
       Number([1..n],i->idx[i]=diag[i])=2 then
      Add(groups,name); w:=[]; bad:=BlistList([1..n],[]);
      for i in [1..n] do
        v:=N;
        for k in [1..Length(s[i])] do
          j:=s[i][k];
          if j<>i then
            if j>=i then Error("Nontriangular table: ",name); fi;
            v:=v-m[i][k]*w[j];
            if i<n then bad[j]:=true; fi;
          fi;
        od;
        w[i]:=v/diag[i]; d:=N/idx[i];
        if w[i]<>0 and w[i]<>Phi(d)*idx[i]/diag[i] then
          Error("Generator mass failed: ",name," row ",i);
        fi;
      od;
      if Sum(w)<>N then Error("Unrestricted sum failed: ",name); fi;
      maximal:=Filtered([1..n-1],i->not bad[i]);
      actions:=actions+Length(maximal);
      for i in maximal do
        om:=Filtered([1..n],j->w[j]>0 and not j in s[i]);
        D:=Sum(om,j->w[j]); r:=D/N-89/325;
        row:=[name,i,idx[i],N,D];
        if r<=0 then
          Add(row,List(om,j->[j,N/idx[j],diag[j],w[j]]));
          if r<0 then Add(viol,row); else Add(ties,row); fi;
        elif best=fail or r<best then best:=r; near:=[row];
        elif r=best then Add(near,row); fi;
      od;
      Print("TABLE ",name," |G|=",N," maximal rows=",Length(maximal),"\n");
    fi;
  od;
  Print("COMPLETE TomLib ",PackageInfo("tomlib")[1].Version," entries=",Length(names),
        " simple tables=",groups," maximal actions=",actions,"\n",
        "violations=",viol," ties=",ties," smallest positive gap=",best,
        " attained at=",near,"\n");
end;
audit(); QUIT;
'''
if which("gap"):
    try:
        g = run([which("gap"), "-q", "-b"], input=gap_program, text=True,
                capture_output=True, timeout=180)
        print(g.stdout, g.stderr, flush=True)
        assert g.returncode == 0 and "COMPLETE TomLib" in g.stdout
    except TimeoutExpired as exc:
        print("TomLib timed out; no catalogue-wide conclusion.", flush=True)
else:
    print("GAP unavailable; no catalogue-wide completion claimed.", flush=True)

# Determine an exact catalogue-independent coverage prefix for the marks
# reconstructed in the preceding runs. This also covers any TomLib entry
# in the prefix, whether or not its library identifier is known.
limit = 3265920
bound = Fraction(89, 325)
group_orders = {}
aliases = {
    "L2(4)": "A5", "L2(5)": "A5", "L2(9)": "A6",
    "L3(2)": "L2(7)", "L4(2)": "A8", "U4(2)": "PSp4(3)",
}
def add(name, N):
    if N <= limit:
        name = aliases.get(name, name)
        assert group_orders.setdefault(name, N) == N

from math import factorial
for n in range(5, 12):
    add(f"A{n}", factorial(n)//2)

# |PSL_d(q)| and |PSU_d(q)| are at least q^(d^2-1)/(2d):
# the product over i>=2 of (1-q^-i) is greater than 1/2.
qs = sorted({p**e for p in map(int, primerange(2, 300))
             for e in range(1, 10) if p**e < 300})
assert 300**3 > 4*limit
for d in range(2, 10):
    if 2**(d*d-1) > 2*d*limit:
        break
    for q in qs:
        if q**(d*d-1) > 2*d*limit:
            break
        for sign, typ in [(1,"L"),(-1,"U")]:
            if (d==2 and (sign==-1 or q<4)) or (d,q,sign)==(3,2,-1):
                continue
            N = q**(d*(d-1)//2)*prod(q**i-sign**i for i in range(2,d+1))//gcd(d,q-sign)
            add(f"{typ}{d}({q})",N)

for m in range(2, 8):
    if 2**(m*(2*m+1)) > 4*limit:
        break
    for q in qs:
        if q**(m*(2*m+1)) > 4*limit:
            break
        if (m,q)==(2,2):
            continue  # Derived subgroup A6.
        N = q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))//gcd(2,q-1)
        add(f"PSp{2*m}({q})",N)
        if m>=3 and q%2:
            add(f"Omega{2*m+1}({q})",N)

# Even orthogonal groups of rank >=4 have order > q^(m(2m-1))/8.
assert 2**28 > 8*limit
for e in range(3, 10, 2):
    q = 2**e
    add(f"Sz({q})",q*q*(q*q+1)*(q-1))
# First remaining exceptional types exceed the cutoff. The nonsimple
# small groups G2(2) and Ree(3) have derived groups U3(3) and L2(8).
assert min(3**6*(3**6-1)*(3**2-1), 17971200,
           27**3*(27**3+1)*(27-1), 2**12*(2**8+2**4+1)*(2**6-1)*(2**2-1)) > limit
for name,N in [("M11",7920),("M12",95040),("J1",175560),
               ("M22",443520),("J2",604800),("M23",10200960)]:
    add(name,N)
# By the sporadic order list, every other sporadic is larger than M23.

# Recompute the Dickson rows throughout the entire prefix, keeping both
# unipotent cyclic classes and the distinct embeddings of subfield groups.
def projective_hist(p,e,general):
    q = p**e
    z = 1 if general else gcd(2,q-1)
    N = q*(q*q-1)//z
    h = Counter({1:1, p:q*q-1})
    for t in ((q-1)//z,(q+1)//z):
        for d in map(int,divisors(t)[1:]):
            h[d] += N//(2*t)*int(totient(d))
    assert sum(h.values())==N
    return h

def dickson(p,e):
    q = p**e
    z = gcd(2,q-1)
    N = q*(q*q-1)//z
    a,b = (q-1)//z,(q+1)//z
    split = p!=2 and e%2==0
    normal = {(1,0):N}
    for t in (a,b):
        for d in map(int,divisors(t)[1:]):
            assert (d,0) not in normal
            normal[d,0] = 2*t
    for j in range(1+split):
        v,r = divmod(N*(p-1)*(1+split),q*q-1)
        assert not r
        normal[p,j] = v
    W = {}
    for c,v in normal.items():
        d = c[0]
        assert N%v==v%d==0
        W[c],r = divmod(N*int(totient(d)),d*(v//d))
        assert not r
    assert sum(W.values())==N

    rows = []
    def test(label,h,one=False,copies=1):
        size = sum(h.values())
        assert N%size==0 and size<N
        for j in range(copies):
            local = {(d,0):v for d,v in h.items()}
            if split and p in h:
                v = local.pop((p,0))
                if one:
                    local[p,j%2] = v
                else:
                    assert v%2==0
                    local[p,0] = local[p,1] = v//2
            assert local.keys()<=W.keys()
            M = {}
            for c,w in W.items():
                M[c],r = divmod((N//size)*local.get(c,0),w)
                assert not r
            assert sum(M[c]*W[c] for c in M)==N
            D = sum(W[c] for c in W if not M[c])
            rows.append((D,N//size,label,j+1))

    test("Borel",{1:1,p:q-1,**{int(d):q*int(totient(d)) for d in divisors(a)[1:]}})
    for label,t,ok in [("N(split)",a,p==2 or q>=13),
                       ("N(nonsplit)",b,p==2 or q not in (7,9))]:
        if ok:
            h = Counter({int(d):int(totient(d)) for d in divisors(t)})
            h[2] += t
            test(label,h)
    for ell in map(int,factorint(e)):
        f = e//ell
        if p**f!=2:
            general = (ell==2 and p!=2)
            test("subfield",projective_hist(p,f,general),general,1+general)
    if p%2:
        if e==1 and q%8 in (3,5) and q%10 not in (1,9):
            test("A4",{1:1,2:3,3:8},True)
        if e==1 and q%8 in (1,7):
            test("S4",{1:1,2:9,3:8,4:6},True,2)
        if q%10 in (1,9) and (e==1 or (e==2 and p%10 in (3,7))):
            test("A5",{1:1,2:15,3:20,5:24},True,2)
    return rows

# Other minima are the integer derangement counts from the previous
# maximal-row runs, not rounded values or partial omitted masses.
minimum = {
    "A5":20,"A6":130,"A7":784,"A8":5824,"A9":66752,"A10":667476,
    "L3(3)":1728,"L3(4)":5760,"L3(5)":120000,"L3(7)":592704,
    "U3(3)":2106,"U3(4)":23100,"U3(5)":50000,
    "PSp4(3)":10044,"PSp4(4)":391560,"PSp6(2)":466668,"Sz(8)":12544,
    "M11":2760,"M12":35310,"M22":149940,"J1":68760,"J2":281952,
}
for q in qs:
    name = f"L2({q})"
    canonical = aliases.get(name,name)
    if q<4 or canonical not in group_orders:
        continue
    (p,e), = factorint(q).items()
    rows = dickson(int(p),int(e))
    D = min(r[0] for r in rows)
    assert minimum.setdefault(canonical,D)==D
    if Fraction(D,group_orders[canonical])<=Fraction(2,7):
        print(name,"minimizing maximal rows (D,degree,H,copy):",
              [r for r in rows if r[0]==D])

uncovered = sorted(set(group_orders)-set(minimum), key=group_orders.get)
assert uncovered==["U4(3)"] and group_orders[uncovered[0]]==limit
covered = sorted(minimum,key=lambda s:(group_orders[s],s))
assert all(group_orders[s]<limit for s in covered)
values = {s:Fraction(minimum[s],group_orders[s]) for s in covered}
best = min(values.values())
print("All nonabelian simple isomorphism types of order strictly below",limit,
      "covered:",len(covered),flush=True)
print("Groups in increasing order:",", ".join(covered))
print("Violations:",[s for s in covered if values[s]<bound],
      "ties:",[s for s in covered if values[s]==bound])
print("Minimum:",best,"gap:",best-bound,"attaining groups:",
      [(s,minimum[s],group_orders[s]) for s in covered if values[s]==best])
print("First group not covered by this order-prefix certificate:",
      uncovered[0],"order",group_orders[uncovered[0]])

# Distinguish the prior research log's equality from any new tie, and
# combine the two order-13 element classes into one cyclic column.
N = 17971200
omitted = [(5,359424),(10,1797120),(13,2*1382400)]
for d,w in omitted:
    normal,r = divmod(N*int(totient(d)),w)
    assert not r and normal%d==0 and N%normal==0
    print("Prior Tits equality: cyclic order",d,"diagonal mark",normal//d,"mass",w)
D = sum(w for _,w in omitted)
print("Prior Tits line action: degree",2925,"|H|",N//2925,
      "D",D,"delta",Fraction(D,N),"margin",325*D-89*N)
```
