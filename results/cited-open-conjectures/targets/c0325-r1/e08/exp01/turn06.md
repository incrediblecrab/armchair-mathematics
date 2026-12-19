```python
from itertools import combinations, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver

# Encode all owners and all contracted rank-two orders in a single SAT
# instance. No cover is fixed. In an affine chart with p vertical at
# infinity, a finite point i sees every nonvertical line through it in
# slope order. Compatibility of these orders gives a common chirotope.
C = combinations
def members(m):
    return tuple(i for i in range(m.bit_length()) if m >> i & 1)

@lru_cache(None)
def automorphisms(G,A):
    n=sum(x.bit_count() for x in G)
    cells=defaultdict(list)
    for i in range(n):
        cells[(tuple(x.bit_count() for x in G if x>>i&1),
               tuple(sorted(x.bit_count() for x in A if x>>i&1)))].append(i)
    cells=list(cells.values())
    gs,aa=set(G),set(A)
    out=[]
    for blocks in product(*(permutations(c) for c in cells)):
        f=list(range(n))
        for c,q in zip(cells,blocks):
            for i,j in zip(c,q): f[i]=j
        def image(m): return sum(1<<f[i] for i in members(m))
        if all(image(x) in gs for x in G) and all(image(x) in aa for x in A):
            out.append(tuple(f))
    return out

class CNF:
    def __init__(self):
        self.n=1
        self.f=[[1]]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*l):
        if 1 in l: return
        s={x for x in l if x!=-1}
        if not any(-x in s for x in s): self.f.append(sorted(s))
    def eq(self,a,b,*guard):
        self.add(*guard,-a,b); self.add(*guard,a,-b)
    def amo(self,l):
        for a,b in C(l,2): self.add(-a,-b)
    def total(self,n):
        o={}
        for i,j in C(range(n),2):
            o[i,j]=self.var(); o[j,i]=-o[i,j]
        for i,j,k in C(range(n),3):
            self.add(-o[i,j],-o[j,k],o[i,k])
            self.add(o[i,j],o[j,k],-o[i,k])
        return o

class Instance(CNF):
    def __init__(self,S,Z,unsafe=True,sym=True,fix_cut=True):
        super().__init__()
        G,A=S; H,B=Z
        n=sum(x.bit_count() for x in G)
        m=sum(x.bit_count() for x in H)
        N=n+m
        self.N=N
        self.parts=(S,Z)
        self.nred=n
        groups=tuple(G)+tuple(x<<n for x in H)
        gi={i:h for h,x in enumerate(groups) for i in members(x)}
        assert set(gi)==set(range(N))
        self.gi=gi
        X=self.total(len(groups)); self.X=X
        Y={}
        for g in groups:
            ll=members(g)
            for (i,j),v in self.total(len(ll)).items(): Y[ll[i],ll[j]]=v
        self.Y=Y
        def xlt(i,j): return X[gi[i],gi[j]]
        def lexlt(i,j): return Y[i,j] if gi[i]==gi[j] else xlt(i,j)

        # Any designated p-line can be the first pencil group in affine
        # x order: take the line at infinity immediately before it in
        # the projective pencil. Only its stabilizer breaks red symmetries.
        cut=max(range(len(G)),key=lambda h:(G[h].bit_count(),-h))
        if fix_cut:
            for h in range(len(groups)):
                if h!=cut: self.add(X[cut,h])
        if sym:
            for c,(g,a),shift in ((0,S,0),(1,Z,n)):
                autos=automorphisms(g,a)
                if c==0 and fix_cut:
                    autos=[f for f in autos if all(G[cut]>>f[i]&1 for i in members(G[cut]))]
                for i in range(n if c==0 else m):
                    for j in sorted({f[i] for f in autos}-{i}):
                        self.add(lexlt(i+shift,j+shift))
                    autos=[f for f in autos if f[i]==i]

        owners={}; pairline={}
        for side,lines,off,opp in ((0,A,0,range(n,N)),(1,B,n,range(n))):
            for h,mask in enumerate(lines):
                pts=tuple(i+off for i in members(mask))
                for i,j in C(pts,2):
                    pairline[i,j]=pairline[j,i]=(side,h)
                row=[]
                for j in opp:
                    v=owners[side,h,j]=self.var(); row.append(v)
                self.add(*row); self.amo(row)
            if unsafe:
                for j in opp: self.add(*(owners[side,h,j] for h in range(len(lines))))
        self.owners=owners; self.pairline=pairline
        rd=[sum(x>>i&1 for x in A) for i in range(n)]
        bd=[sum(x>>j&1 for x in B) for j in range(m)]
        slack=n*m-sum(rd)-sum(bd)
        if slack<0: self.add()
        for i in range(n):
            for j in range(n,N):
                row=[owners[0,h,j] for h,x in enumerate(A) if x>>i&1]
                row.extend(owners[1,h,i] for h,x in enumerate(B) if x>>(j-n)&1)
                self.amo(row)
                if slack==0 or (unsafe and (rd[i]==m-2 or bd[j-n]==n-2)):
                    self.add(*row)
        for (c,h,j),v in owners.items():
            if (A[h].bit_count()+bd[j-n]>n if c==0 else B[h].bit_count()+rd[j]>m):
                self.add(-v)

        def tie(i,j,k):
            # For three distinct points outside a single vertical line.
            r=[q for q in (i,j,k) if q<n]
            b=[q for q in (i,j,k) if q>=n]
            if not r or not b:
                a=pairline.get((i,j))
                return 1 if a is not None and a==pairline.get((i,k)) else -1
            same,other=(r,b) if len(r)==2 else (b,r)
            idx=pairline.get(tuple(same))
            return -1 if idx is None else owners[*idx,other[0]]
        self.tie=tie
        # tau[i,j,k] means slope(ij)<slope(ik). Partners on a known
        # one-color flat through i are represented by a single node.
        tau={}
        for i in range(N):
            nodes=defaultdict(list)
            for j in range(N):
                if gi[j]==gi[i]: continue
                key=('flat',pairline[i,j]) if (j<n)==(i<n) else ('opp',j)
                nodes[key].append(j)
            lists=list(nodes.values())
            o={}
            for jj,kk in C(range(len(lists)),2):
                j,k=lists[jj][0],lists[kk][0]
                t=tie(i,j,k); u=self.var()
                if t==-1:
                    v=-u
                else:
                    v=self.var()
                    self.add(-u,-v); self.add(-u,-t); self.add(-v,-t)
                    self.add(u,v,t)
                o[jj,kk]=u; o[kk,jj]=v
            for j,k,h in permutations(range(len(lists)),3):
                # Transitivity of >=, including ties.
                self.add(o[j,k],o[k,h],-o[j,h])
            for j,L in enumerate(lists):
                for k,M in enumerate(lists):
                    v=-1 if j==k else o[j,k]
                    for u in L:
                        for w in M: tau[i,u,w]=v
        self.tau=tau

        between={}
        def mid(i,j,k):
            # k strictly between i and j in x.
            a,b=sorted((gi[i],gi[j])); c=gi[k]
            key=(a,b,c)
            if key not in between:
                u,v=X[a,c],X[b,c]
                t=between[key]=self.var()
                self.eq(t,v,-(-u))  # u false => t=v
                self.eq(t,-v,-u)   # u true => t=!v
            return between[key]
        def link(i,j,k):
            # chi(i,j,k) computed at i and at j must agree. If k lies
            # between i and j, reverse j's comparison; a tie stays a tie.
            b=mid(i,j,k)
            self.eq(tau[i,j,k],tau[j,i,k],b)
            self.eq(tau[i,j,k],tau[j,k,i],-b)
        for i,j,k in C(range(N),3):
            if gi[i]==gi[j]==gi[k]: continue
            if len({gi[i],gi[j],gi[k]})==3:
                link(i,j,k); link(j,k,i)
            else:
                u,v,w=next((a,b,c) for a,b,c in ((i,j,k),(i,k,j),(j,k,i)) if gi[a]==gi[b])
                # s(w,v)-s(w,u)=(y_v-y_u)/(x_u-x_w).
                t=tau[w,u,v]; x=xlt(w,u); y=Y[u,v]
                self.eq(t,y,-x); self.eq(t,-y,x)

    def verify(self,model):
        pos={v for v in model if v>0}
        def bit(v): return (v in pos) if v>0 else (-v not in pos)
        N=self.N; gi=self.gi; X=self.X
        def sx(i,j): return 1 if bit(X[gi[i],gi[j]]) else -1
        def sy(i,j): return 1 if bit(self.Y[i,j]) else -1
        def ch(i,j,k):
            if k==N:
                return 0 if gi[i]==gi[j] else sx(i,j)
            if gi[j]==gi[i]:
                return 0 if gi[k]==gi[i] else -sy(i,j)*sx(i,k)
            if gi[k]==gi[i]:
                return sy(i,k)*sx(i,j)
            u=self.tau[i,j,k]; v=self.tau[i,k,j]
            return sx(i,j)*sx(i,k)*(int(bit(u))-int(bit(v)))
        # p=(0,1,0) would give -sx; choose its negative as representative.
        chi={}
        for i,j,k in C(range(N+1),3):
            s=ch(i,j,k)
            for t,e in (((i,j,k),1),((j,k,i),1),((k,i,j),1),
                        ((j,i,k),-1),((k,j,i),-1),((i,k,j),-1)):
                chi[t]=s*e
            if k!=N:
                assert ch(j,k,i)==ch(k,i,j)==s
                t=self.tie(i,j,k)
                assert (s==0)==(gi[i]==gi[j]==gi[k] or bit(t))
        for i in range(N+1):
            for a,b,c,d in C([v for v in range(N+1) if v!=i],4):
                t=(chi[i,a,b]*chi[i,c,d],-chi[i,a,c]*chi[i,b,d],chi[i,a,d]*chi[i,b,c])
                assert (max(t)>0)==(min(t)<0),(i,a,b,c,d,t)
        code=''.join('0' if chi[t]==0 else '+' if chi[t]>0 else '-' for t in C(range(N+1),3))
        return sorted(k for k,v in self.owners.items() if bit(v)),code

def run(tag,S,Z,seconds,unsafe=True):
    t0=monotonic()
    p=Instance(S,Z,unsafe)
    with Solver(name='g4',bootstrap_with=p.f) as s:
        timer=Timer(seconds,s.interrupt); timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print(tag,("UNSAT" if ans is False else "UNKNOWN" if ans is None else "GP-feasible"),
              p.n,"variables",len(p.f),"clauses","conflicts",s.accum_stats()['conflicts'],
              "seconds",round(monotonic()-t0,2),flush=True)
        if ans:
            o,code=p.verify(s.get_model())
            print("Independently checked every GP relation; signs digest",sha256(code.encode()).hexdigest(),flush=True)
            if unsafe: print("Structures:",S,Z,"owners:",o,"triple signs:",code,flush=True)
    return ans

def det(a,b,c):
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def from_coords(P,points):
    G=set(); A=set()
    for q in points: G.add(sum(1<<i for i,z in enumerate(points) if not det(P,q,z)))
    for i,j in C(range(len(points)),2):
        if det(P,points[i],points[j]):
            A.add(sum(1<<k for k,z in enumerate(points) if not det(points[i],points[j],z)))
    return tuple(sorted(G)),tuple(sorted(A))
p=(1,0,0)
ctrlR=[(-1,0,1),(1,0,1),(0,-1,1),(0,0,1),(0,1,1)]
ctrlB=[(0,1,0),(-1,-2,1),(-1,2,1),(1,-2,1),(1,2,1)]
assert run("Real nice (1,5,5) control",from_coords(p,ctrlR),from_coords(p,ctrlB),8,False) is True

s6=((7,504),(9,10,12,17,18,20,33,34,36,65,66,68,129,130,132,257,258,260))
z6=((1,2,4,504),(11,12,18,21,33,38,65,66,68,129,130,132,257,258,260))
s2=((12,18,32,65,128,256),(11,21,33,38,66,68,129,130,132,257,258,260,504))
z2=((2,8,16,96,132,257),(21,26,38,41,80,136,195,258,332,432))
s4=((2,4,24,225,256),(11,21,38,40,48,68,72,130,144,257,288,338,396))
z4=((11,48,68,128,256),(21,24,38,40,72,130,144,225,257,288,338,396))
for tag,S,Z,sec in [
    ("Formerly budget-limited (4658,5164)",s6,z6,65),
    ("Local-extension survivor (5159,15362)",s2,z2,65),
    ("Sweep-SAT, known impossible one-color restriction",s4,z4,25),
    ("Same six-pencil structure on both sides",z6,z6,45),
    ("Mixed six-pencil and locally feasible structure",z6,z2,45)]:
    if run(tag,S,Z,sec) is True: break
```
