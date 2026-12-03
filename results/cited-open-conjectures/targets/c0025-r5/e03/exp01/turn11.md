```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial, gcd, lcm, prod
import networkx as nx

T, J = 211341312, 4245696
F = 2**24 * 3 * 63 * 255 * 4095
cut = Q(89,325)
classes = {
    T: [(1,T,1),(2,3072,1),(2,258048,1),(3,648,1),(3,1512,1),
        (4,64,1),(4,1536,1),(4,3584,1),(6,24,1),(6,72,1),
        (7,49,1),(7,1176,3),(8,32,2),(9,54,3),(12,12,1),
        (13,13,3),(14,56,3),(18,18,3),(21,21,3),(28,28,3)],
    J: [(1,J,1),(2,576,1),(3,162,2),(3,729,1),(3,5832,2),
        (4,96,2),(6,18,2),(6,72,2),(7,7,1),(8,8,2),(9,27,3),
        (12,12,2),(13,13,2)]}
mass = {F:{1:Q(16777216,197358525),3:Q(5312,25515),5:Q(16,225),
           7:Q(16,147),9:Q(4,27),13:Q(1,13),15:Q(4,45),
           17:Q(2,17),21:Q(2,21)}}
for g,rows in classes.items():
    mass[g] = Counter()
    for o,c,k in rows:
        mass[g][o] += Q(k,c)
assert all(sum(m.values())==1 for m in mass.values())

def captest(g,n):
    lo = sum(m for o,m in mass[g].items() if n%o)
    if g==F and n%7==0 and n%49:
        lo += sum(mass[g][o]/2 for o in (7,21) if n%o==0)
    return lo

# Recompute the rank-one class bounds, including the alias L3(2)=L2(7).
# Do not assume a subgroup embedding extends to its automorphism group:
# compute separate matchings for the socle and its possible extension.
def rank_one(q):
    def times(a,b):
        if q!=8:
            return a*b%q
        x = 0
        while b:
            if b&1:
                x ^= a
            b >>= 1
            a = (a<<1) ^ (11 if a&4 else 0)
        return x
    def add(a,b):
        return a^b if q==8 else (a+b)%q
    def comp(a,b):
        return tuple(a[i] for i in b)
    def inverse(p):
        r = [0]*len(p)
        for i,j in enumerate(p):
            r[j] = i
        return tuple(r)
    one = tuple(range(q+1))
    rec = [q]+[next(j for j in range(1,q) if times(i,j)==1)
               for i in range(1,q)]
    trans = [tuple(add(i,a) for i in range(q))+(q,)
             for a in ((1,2,4) if q==8 else (1,))]
    minus = 1 if q==8 else q-1
    inversion = (q,)+tuple(times(minus,rec[i]) for i in range(1,q))+(0,)
    if q==8:
        outer = tuple(times(i,i) for i in range(q))+(q,)
        out = 3
    else:
        squares = {times(i,i) for i in range(1,q)}
        d = min(set(range(1,q))-squares)
        outer = tuple(times(d,i) for i in range(q))+(q,)
        out = 2
    for ext in (False,True):
        gs = trans+[inversion]+([outer] if ext else [])
        ig = list(map(inverse,gs))
        H,first = [one],{one}
        for x in H:
            for a in gs:
                y = comp(x,a)
                if y not in first:
                    H.append(y)
                    first.add(y)
        n = len(H)
        assert n==q*(q*q-1)//gcd(2,q-1)*(out if ext else 1)
        table = []
        for x in H:
            if x not in first:
                continue
            first.remove(x)
            orb = [x]
            for y in orb:
                for a,b in zip(gs,ig):
                    z = comp(b,comp(y,a))
                    if z in first:
                        first.remove(z)
                        orb.append(z)
            o = 1
            seen = set()
            for i in one:
                if i not in seen:
                    j,k = i,0
                    while j not in seen:
                        seen.add(j)
                        j,k = x[j],k+1
                    o = lcm(o,k)
            assert n%len(orb)==0
            table.append((o,n//len(orb)))
        assert sum(Q(1,c) for o,c in table)==1
        yield table

def match(g,table):
    graph = nx.Graph()
    parent = [(o,c) for o,c,k in classes[g] for _ in range(k)]
    for i,(o,c) in enumerate(parent):
        for j,(r,z) in enumerate(table):
            if o==r and c%z==0:
                graph.add_edge((0,i),(1,j),weight=g//c)
    M = nx.max_weight_matching(graph)
    return 1-Q(sum(graph[a][b]["weight"] for a,b in M),g)

special = {
    (F,"C4(2)"):Q(14305,45864),
    (F,"2D4(2)"):min(Q(1139,3822),Q(2080327,5503680)),
    (F,"G2(4)"):Q(8273,22491),
    (F,"3D4(2)"):Q(7883,23800),
    (J,"L3(3)"):min(Q(84277,163296),Q(751,2268)),
    (J,"U3(3)"):min(Q(1675,4212),Q(1441,4212)),
    (T,"L3(3)"):Q(242,441),
    (T,"U3(3)"):Q(53,117)}
for q in (7,8,13):
    tabs = list(rank_one(q))
    for g in (T,J):
        bounds = [match(g,h) for h in tabs]
        special[g,f"L2({q})"] = min(bounds)
        if q==7:
            special[g,"L3(2)"] = min(bounds)
        print(g,"socle L2("+str(q)+")","matching bounds (simple,full Aut)",
              *bounds,flush=True)

def candidates():
    for d in range(5,11):
        yield "A"+str(d),factorial(d)//2,4 if d==6 else 2,[]
    yield "J2",604800,2,[]
    yield "Tits",17971200,2,[]
    for p,e in [(2,24),(3,6),(5,2),(7,2),(13,1),(17,1)]:
        for f in range(1,e+1):
            q = p**f
            for d in range(2,9):
                if f*d*(d-1)//2>e:
                    continue
                for ep in ((1,) if d==2 else (1,-1)):
                    if (d==2 and q<4) or (ep==-1 and d==3 and q==2):
                        continue
                    z = gcd(d,q-ep)
                    n = q**(d*(d-1)//2)*prod(q**i-ep**i for i in range(2,d+1))//z
                    tor = [(q**d-ep**d)//((q-ep)*z)]
                    if d==2:
                        tor.append((q-1)//z)
                    yield f"{'L' if ep==1 else 'U'}{d}({q})",n,z*f*(2 if d>=3 else 1),tor
            for r in range(2,5):
                if f*r*r<=e and (r,q)!=(2,2):
                    z = gcd(2,q-1)
                    n = q**(r*r)*prod(q**(2*i)-1 for i in range(1,r+1))//z
                    for typ in (("B","C") if p!=2 and r>=3 else ("C",)):
                        yield f"{typ}{r}({q})",n,z*f*(2 if r==2 and p==2 else 1),[(q**r+j)//z for j in (-1,1)]
            for r in range(4,6):
                if f*r*(r-1)<=e:
                    for ep in (1,-1):
                        z = gcd(4,q**r-ep)
                        n = q**(r*(r-1))*(q**r-ep)*prod(q**(2*i)-1 for i in range(1,r))//z
                        yield f"{'D' if ep==1 else '2D'}{r}({q})",n,z*f*(6 if r==4 and ep==1 else 2),[]
            if 6*f<=e and q>2:
                yield f"G2({q})",q**6*(q*q-1)*(q**6-1),f*(2 if p==3 else 1),[]
            if 12*f<=e:
                yield f"3D4({q})",q**12*(q**8+q**4+1)*(q**6-1)*(q*q-1),3*f,[]
            if p==2 and f%2 and f>=3:
                yield f"Sz({q})",q*q*(q*q+1)*(q-1),f,[]
            if p==3 and f%2 and f>=3:
                yield f"2G2({q})",q**3*(q**3+1)*(q-1),f,[]

def possible(g,s,n,tor):
    if n>=g or g%n:
        return False
    if g==T and s=="L2(27)":
        # A nontrivial 3^3-weight on the faithful D4 vector module
        # would have 13 distinct conjugates under the Singer complement.
        return False
    return all((o//(o&-o) if g==F else o) in mass[g] for o in tor)

def l2test(g,q,a):
    p = next(p for p in (2,3,5,7,13,17) if q%p==0)
    z = gcd(2,q-1)
    def can(o):
        t = o//gcd(o,a)
        return t==p or ((q-1)//z)%t==0 or ((q+1)//z)%t==0
    return sum(m for o,m in mass[g].items() if not can(o))

for g,title in [(T,"3D4(2)"),(J,"G2(3)"),(F,"F4(2)")]:
    cand = [(s,n,a,tor) for s,n,a,tor in candidates() if possible(g,s,n,tor)]
    single = []
    for s,n,a,tor in cand:
        lo = max(captest(g,gcd(g,n*a)),special.get((g,s),0))
        if s.startswith("L2("):
            lo = max(lo,l2test(g,int(s[3:-1]),a))
        single.append((lo,s))
    multiple = []
    for (s,n,a,_),(t,m,b,_) in combinations_with_replacement(cand,2):
        if g%(n*m) or any((n*m)%p==0 for p in (13,17)):
            continue
        if n%5==0 and m%7==0 or n%7==0 and m%5==0:
            continue
        if g==J:
            assert n%7==m%7==0
            continue
        if g==T:
            assert n%7==m%7==0
            if (1176//7)%n or (1176//7)%m:
                continue
            assert n==m==168
            lo = Q(53,117)
        else:
            lo = captest(g,gcd(g,2*n*m*a*b))
        multiple.append((lo,s,t))
    if g==F:
        loc = [(Q(676499,1461915),"parabolic")]
        for p,rmax,cc in [(3,5,[46656,4354560]),(5,2,[3600]),
                           (7,2,[1176]),(13,1,[13]),(17,1,[17])]:
            for r in range(1,rmax+1):
                gl = prod(p**r-p**i for i in range(r))
                for c in cc:
                    if c%p**r:
                        continue
                    cap = gcd(F,c*gl)
                    for ell,cl in [(7,1176),(13,13),(17,17)]:
                        if gl%ell and cl%p**r:
                            while cap%ell==0:
                                cap//=ell
                    loc.append((captest(F,cap),f"normal {p}^{r}"))
    elif g==T:
        loc = [(Q(7505,17199),"parabolic"),(Q(84913,163072),"normal 3, C=1512"),
               (captest(T,1296),"normal 3, C=648"),(Q(355,637),"normal 3^r, r>=2"),
               (captest(T,294),"normal 7, C=49"),(captest(T,2352),"normal 7, C=1176"),
               (captest(T,1176),"normal 7^2"),(captest(T,52),"normal 13")]
    else:
        loc = [(Q(1501,2912),"parabolic"),(Q(101,234),"normal 2^r, 7 divides |H|"),
               (Q(27,91),"normal 2^r, 7 absent"),(captest(J,42),"normal 7"),
               (captest(J,78),"normal 13")]
    print(title,"weakest single-factor bounds",sorted(single)[:4],
          "weakest multiple-factor bound",min(multiple) if multiple else "impossible",
          "weakest local bound",min(loc),flush=True)
    lo = min(min(single)[0],min(loc)[0],min(multiple)[0] if multiple else 1)
    d = g*lo
    assert d.denominator==1
    print(title,"uniform delta >=",lo,"D >=",d,"325D-89|G| >=",325*d-89*g,flush=True)
    assert lo>cut

B = 4096*7
triality = {T//(9*B):Q(7505,17199),T//(3*B):Q(29522,51597),
            17472:Q(284261,366912),69888:Q(84913,163072),
            89856:Q(323095,539136),163072:Q(197139,326144),
            179712:Q(3346547,4313088),4064256:Q(12246095,16257024)}
for n,delta in sorted(triality.items()):
    d = T*delta
    assert d.denominator==1 and T%n==0
    print("3D4(2) degree",n,"exact D",d,"delta",delta,"margin",325*d-89*T)
tits = 17971200
d = (Q(3,25)+Q(2,13))*tits
print("Tits line control",d,d/tits,325*d-89*tits)
```
