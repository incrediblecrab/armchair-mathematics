```python
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb, prod, lcm

# Compute the exact extremum at n=9 without an LP or MIP oracle.
n = 9
E = 511
def bits(s):
    while s:
        e = s & -s
        yield e
        s -= e

def calibrate(a,b):
    cap = (a,b-a,n-b)
    def rk(s):
        return min(sum(s),2+s[1]+s[2],3+s[2],4)
    def dr(s):
        return sum(s)-4+rk(tuple(k-i for k,i in zip(cap,s)))
    def flats(r):
        return sorted(((s,r(s)) for s in product(*(range(k+1) for k in cap))
                       if all(s[i]==cap[i] or r(s[:i]+(s[i]+1,)+s[i+1:])>r(s)
                              for i in range(3))),key=lambda z:z[1])
    def mult(s,t):
        return prod(comb(j,i) for i,j in zip(s,t))
    f = flats(rk)
    I = Counter()
    for u,k in f:
        if k==3:
            for v,j in f:
                if j==2 and (m:=mult(v,u)):
                    I[sum(v),sum(u)] += mult(u,cap)*m
    f = flats(dr)
    def ev(t):
        h=[1,1]
        for j in range(2,6): h.append(h[-1]-t*h[-2])
        D={}
        for u,k in f:
            if k==0: D[u]=(k,1); continue
            z=sum(mult(v,u)*c*h[k-j-int(k==5)] for v,(j,c) in D.items() if mult(v,u))
            if k==5: return z
            D[u]=(k,-z)
    z,p,m=ev(0),ev(1),ev(-1)
    return I,(z,(p-m)//2,(p+m)//2-z)

W={}
for a in range(2,8):
    for b in range(a+1,9):
        I,g=calibrate(a,b)
        diag=I.pop((a,b))
        W[a,b]=tuple(Q(c-sum(v*W[h][j] for h,v in I.items()),diag)
                     for j,c in enumerate(g))
den=lcm(*(c.denominator for g in W.values() for c in g))
W={h:tuple(int(c*den) for c in g) for h,g in W.items()}

def canon(m,ls):
    lines=frozenset(ls)
    if not lines: return ()
    ee=tuple(1<<j for j in range(m))
    star={e:tuple(l for l in lines if l&e) for e in ee}
    twins={e:{f for f in ee if all((l^(e|f)) in lines for l in lines
                                   if bool(l&e)!=bool(l&f))} for e in ee}
    def search(part):
        while True:
            colors={l:tuple((s&l).bit_count() for s in part) for l in lines}
            new=[]
            for s in part:
                groups=defaultdict(int)
                for e in bits(s):
                    groups[tuple(sorted(colors[l] for l in star[e]))]|=e
                new.extend(groups[k] for k in sorted(groups))
            if len(new)==len(part): break
            part=new
        if len(part)==m:
            return tuple(sorted(sum(1<<i for i,e in enumerate(part) if e&l) for l in lines))
        i=min((i for i,s in enumerate(part) if s&(s-1)),key=lambda i:part[i].bit_count())
        s=part[i]; used=set(); best=None
        for e in bits(s):
            if e in used: continue
            used.update(twins[e])
            ans=search(part[:i]+[e,s^e]+part[i+1:])
            if best is None or ans<best: best=ans
        return best
    return search([(1<<m)-1])

systems={()}
counts=[]
for m in range(1,n):
    out=set()
    pairs=[sum(z) for z in combinations(bits((1<<m)-1),2)]
    e=1<<m
    for ls in systems:
        lines=list(ls)+[z for z in pairs if not any(z&l==z for l in ls)]
        old=set(ls)
        def extend(i,used,sel):
            out.add(canon(m+1,(old-set(sel))|{e|z for z in sel}))
            for j in range(i,len(lines)):
                z=lines[j]
                if not z&used: extend(j+1,used|z,sel+[z])
        extend(0,0,[])
    systems=out
    counts.append(len(out))
assert counts==[1,2,3,5,10,24,69,384]
print("Line-system counts on 2,...,9 points:",counts,flush=True)

pairs=[sum(z) for z in combinations(bits(E),2)]
triples=[sum(z) for z in combinations(bits(E),3)]
def score(g):
    a,b,c=g
    return 357*(175*a+31*c)-2*31*175*b
def plane_data(ls):
    lines=list(ls)+[z for z in pairs if not any(z&l==z for l in ls)]
    tri=[z for z in triples if not any(z&l==z for l in ls)]
    if not tri: return
    independent=[False]*(E+1)
    for s in range(E+1):
        independent[s]=s.bit_count()>=3 and not any(s&l==s for l in ls)
    def close(s):
        while True:
            t=s
            for l in ls:
                if (l&s).bit_count()>=2: s|=l
            if t==s: return s
    atoms=set(map(close,tri))
    while True:
        for s,t in combinations(sorted(atoms),2):
            if independent[s&t]:
                atoms.difference_update((s,t))
                atoms.add(close(s|t))
                break
        else: break
    if E in atoms: return
    atoms=sorted(atoms)
    def vec(p):
        return tuple(map(sum,zip(*(W[l.bit_count(),p.bit_count()]
                                   for l in lines if l&p==l))))
    base=list(map(vec,atoms))
    vals=list(map(score,base))
    moves=[]
    zero=0
    for p in range(1,E):
        if not independent[p] or p in atoms or close(p)!=p: continue
        if any(independent[s&p] and s&p!=s for s in atoms): continue
        ix=[i for i,s in enumerate(atoms) if s&p==s]
        assert len(ix)>=2
        g=vec(p)
        gain=score(g)-sum(vals[i] for i in ix)
        if gain>0:
            moves.append((gain,p,sum(1<<i for i in ix),g))
        zero+=gain==0
    return atoms,base,sorted(moves,reverse=True),zero

def optimum(ls):
    data=plane_data(ls)
    if data is None: return
    atoms,base,moves,zero=data
    # A proper plane is a union of atoms in the sense of covering their
    # independent triples. Any disjoint choice of replacements extends to an
    # exact cover by leaving all unclaimed atoms as separate planes. Thus
    # dropping a nonpositive-gain replacement never lowers the optimum.
    d=len(moves)
    compat=[sum(1<<j for j in range(i+1,d) if not moves[i][2]&moves[j][2])
            for i in range(d)]
    start=sum(map(score,base))
    best=start; chosen=(); nodes=0
    def dfs(avail,v,sel):
        nonlocal best,chosen,nodes
        nodes+=1
        if v>best: best,chosen=v,sel
        while avail:
            u=avail&-avail
            i=u.bit_length()-1
            avail-=u
            dfs(avail&compat[i],v+moves[i][0],sel+(i,))
    dfs((1<<d)-1,start,())
    used=0
    for i in chosen: used |= moves[i][2]
    P=[s for j,s in enumerate(atoms) if not used>>j&1]+[moves[i][1] for i in chosen]
    assert all(sum(t&p==t for p in P)==1 for t in triples if not any(t&l==t for l in ls))
    G=tuple(map(sum,zip(*([g for j,g in enumerate(base) if not used>>j&1]
                         +[moves[i][3] for i in chosen]))))
    assert all(x%den==0 for x in G)
    G=tuple(x//den for x in G)
    assert score(G)*den==best
    return best//den,G,P,nodes,zero

def labels(s):
    return ''.join(str(e.bit_length()-1) for e in bits(s))
rows=[]
nodecount=Counter()
for ls in sorted(systems):
    z=optimum(ls)
    if z is None: continue
    val,G,P,nodes,zero=z
    nodecount[len(ls)]+=nodes
    rows.append((val,G,tuple(map(labels,ls)),tuple(sorted(labels(p) for p in P if p.bit_count()>3)),zero))
rows.sort(reverse=True)
print("Admissible line systems:",len(rows),"; no rank-4 erection:",len(systems)-len(rows))
print("Exhaustive positive-gain packing nodes:",sum(nodecount.values()),
      "; by number of long lines:",sorted(nodecount.items()))
print("Tangent maxima across systems: positive, zero, negative:",
      sum(x[0]>0 for x in rows),sum(x[0]==0 for x in rows),sum(x[0]<0 for x in rows))
print("Top five (tangent score, gamma, long lines, large planes, number of zero-gain moves):")
for row in rows[:5]: print(row)
if rows[0][0]==0 and rows[0][1]==(31,357,175):
    print("Sharp global n=9 minimum B^2/(4AC):",Q(357**2,4*31*175))
```
