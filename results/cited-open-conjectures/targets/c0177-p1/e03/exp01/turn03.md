```python
from itertools import combinations, permutations, product
from collections import Counter, deque
from math import factorial, prod
from random import Random
from time import monotonic
import base64, zlib
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
rng = Random(612313)
R = (1,1,2,3)
ij = list(combinations(range(6),2))
P = list(permutations(range(6)))
pm = [tuple(ij.index(tuple(sorted((p[i],p[j])))) for i,j in ij) for p in P]

def census():
    seen, ans = set(), []
    def visit(i,rem,v):
        if i==5:
            if rem[5] or v in seen:
                return
            orb = {tuple(v[j] for j in g) for g in pm}
            seen.update(orb)
            q = [[0]*6 for _ in range(6)]
            for (a,b),m in zip(ij,v):
                q[a][b]=q[b][a]=m
            S={0}
            for _ in range(5):
                S |= {b for a in S for b in range(6) if q[a][b]}
            if len(S)!=6:
                return
            opts=[]
            for L in combinations(range(6),3):
                if 0 not in L:
                    continue
                T=tuple(x for x in range(6) if x not in L)
                opts.append((sum(q[a][b] for a in L for b in T),L,T))
            h,L,T=min(opts)
            ans.append((h,v,L,T,len(orb)*120**6//prod(factorial(x) for x in v)))
            return
        def row(j,left,t):
            if j==6:
                if not left:
                    rr=rem[:]
                    for b,x in enumerate(t,i+1):
                        rr[b]-=x
                    visit(i+1,rr,v+tuple(t))
                return
            for x in range(max(0,left-sum(rem[j+1:])),min(left,rem[j])+1):
                row(j+1,left-x,t+[x])
        row(i+1,rem[i],[])
    visit(0,[5]*6,())
    return sorted(ans)

def dist(n,edges):
    adj=[[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    out=[]
    for a in range(n):
        d=[99]*n
        d[a]=0
        Q=deque([a])
        while Q:
            u=Q.popleft()
            for v in adj[u]:
                if d[v]==99:
                    d[v]=d[u]+1
                    Q.append(v)
        out.append(d)
    return np.array(out,dtype=np.int8)

def cnf(d):
    F=[]
    for u in range(len(d)):
        colors=list(range(4*u+1,4*u+5))
        F.append(colors)
        F.extend([-x,-y] for x,y in combinations(colors,2))
    for u,v in combinations(range(len(d)),2):
        F.extend([-(4*u+c+1),-(4*v+c+1)] for c,r in enumerate(R) if d[u,v]<=r)
    return F

def proof(edges):
    edges=sorted(tuple(sorted(e)) for e in edges)
    d=dist(30,edges)
    assert len(set(edges))==45 and d.max()<30 and np.all((d==1).sum(axis=1)==3)
    F=cnf(d)
    print("CANDIDATE edges",edges,flush=True)
    with Solver(name='g3',bootstrap_with=F,with_proof=True) as s:
        assert not s.solve()
        pf=s.get_proof()
    added=[]
    with Solver(name='m22',bootstrap_with=F) as s:
        for ln in list(pf)+['0']:
            if ln.startswith('d'):
                continue
            c=list(map(int,ln.split()))
            assert c.pop()==0
            ok,_=s.propagate(assumptions=[-x for x in c])
            assert not ok
            added.append(ln)
            if not c:
                break
            s.add_clause(c)
    assert added[-1].strip()=='0'
    print("RUP verified:",len(F),"input clauses;",len(added),"additions; zlib+base85",
          base64.b85encode(zlib.compress(('\n'.join(added)+'\n').encode(),9)).decode(),flush=True)
    raise SystemExit

D5=[tuple((a+s*i)%5 for i in range(5)) for a in range(5) for s in (-1,1)]
orders=[(0,)+s for s in permutations(range(1,5)) if s[0]<s[-1]]
orderid={o:i for i,o in enumerate(orders)}
def normalize(w):
    return min(tuple(w[i] for i in g) for g in D5)
swaps={}
for j in range(4):
    def sw(x):
        return j+1 if x==j else j if x==j+1 else x
    swaps[j]=[orderid[normalize(tuple(map(sw,o)))] for o in orders]
cyc=[(5*b+i,5*b+(i+1)%5) for b in range(3) for i in range(5)]

class Geom:
    def __init__(self,edges):
        self.edges=edges
        self.d=dist(15,edges)
        self.s=Solver(name='m22',bootstrap_with=cnf(self.d))
        self.cache={}
        self.witness=[]
        self.ban=np.zeros((15,4,4),dtype=np.uint64)
        for u,c,t in product(range(15),range(4),range(4)):
            self.ban[u,c,t]=sum(1<<(4*v+c) for v in range(15) if self.d[u,v]<t)

class Side:
    def __init__(self,counts,ends):
        tok=[0]*3
        links,gens,ports=[],[],[]
        for (a,b),m in zip(combinations(range(3),2),counts):
            for j in range(m):
                links.append((5*a+tok[a]+j,5*b+tok[b]+j))
                if j:
                    gens.append((a,tok[a]+j-1,b,tok[b]+j-1))
            tok[a]+=m
            tok[b]+=m
        fixed=tok[:]
        for a in ends:
            ports.append(5*a+tok[a])
            tok[a]+=1
        assert tok==[5]*3
        loc=[]
        for a in range(3):
            tab=[]
            for o in orders:
                # Forget cut-token names only to select coordinates. Keep their
                # actual individual locations in the ordered port vector.
                images=[tuple(o[i] for i in g) for g in D5]
                best=min(images,key=lambda w:(tuple(j if j<fixed[a] else 5 for j in w),w))
                tab.append([5*a+best.index(j) for j in range(5)])
            loc.append(tab)
        groups={}
        seen=set()
        for w in product(range(12),repeat=3):
            if w in seen:
                continue
            seen.add(w)
            stack=[w]
            while stack:
                z=stack.pop()
                for a,i,b,j in gens:
                    x=list(z)
                    x[a],x[b]=swaps[i][z[a]],swaps[j][z[b]]
                    x=tuple(x)
                    if x not in seen:
                        seen.add(x)
                        stack.append(x)
            at=sum((loc[a][w[a]] for a in range(3)),[])
            es=tuple(sorted((at[x],at[y]) for x,y in links))
            groups.setdefault(es,set()).add(tuple(at[x] for x in ports))
        self.groups=[]
        self.geoms=[]
        pp=[]
        for es,ps in sorted(groups.items()):
            ps=sorted(ps)
            g=Geom(cyc+list(es))
            sl=slice(len(pp),len(pp)+len(ps))
            self.groups.append((sl,g))
            self.geoms.extend([g]*len(ps))
            pp.extend(ps)
        self.p=np.array(pp,dtype=np.intp)
        self.n=len(pp)
        self.h=len(ends)
        self.pairs=list(combinations(range(self.h),2))
        self.adj=np.zeros((self.n,len(self.pairs)),dtype=bool)
        for sl,g in self.groups:
            for j,(e,f) in enumerate(self.pairs):
                self.adj[sl,j]=g.d[self.p[sl,e],self.p[sl,f]]==1
    def fixed(self,t):
        valid=np.zeros(self.n,dtype=bool)
        cdist=np.zeros((self.n,self.h,4),dtype=np.int8)
        bad=[(u,v,R[t[u]]) for u,v in combinations(range(15),2) if t[u]==t[v]]
        for sl,g in self.groups:
            if any(g.d[u,v]<=r for u,v,r in bad):
                continue
            valid[sl]=True
            table=np.full((15,4),9,dtype=np.int8)
            for c in range(4):
                nodes=[i for i in range(15) if t[i]==c]
                if nodes:
                    table[:,c]=g.d[:,nodes].min(axis=1)
            cdist[sl]=table[self.p[sl]]
        return valid,cdist
    def supported(self,req,oppD):
        result=np.zeros(self.n,dtype=bool)
        indices=[j for j,(e,f) in enumerate(self.pairs) if oppD[e] and oppD[f]]
        possible=~np.any(self.adj[:,indices],axis=1)
        for sl,g in self.groups:
            masks=np.zeros(sl.stop-sl.start,dtype=np.uint64)
            for e in range(self.h):
                for c in range(4):
                    if req[e,c]:
                        masks |= g.ban[self.p[sl,e],c,req[e,c]]
            eligible=possible[sl]
            sub=result[sl]
            for w in g.witness:
                sub |= eligible & ((masks & np.uint64(w))==0)
            for i in np.flatnonzero(eligible & ~sub):
                if sub[i]:
                    continue
                m=int(masks[i])
                if m not in g.cache:
                    y=m
                    ass=[]
                    while y:
                        bit=y&-y
                        ass.append(-bit.bit_length())
                        y-=bit
                    if g.s.solve(assumptions=ass):
                        w=sum(1<<(x-1) for x in g.s.get_model() if 1<=x<=60)
                        assert not w&m and w.bit_count()==15
                        g.cache[m]=w
                        g.witness.append(w)
                        if len(g.witness)>20:
                            del g.witness[0]
                    else:
                        g.cache[m]=0
                w=g.cache[m]
                if w:
                    sub |= eligible & ((masks & np.uint64(w))==0)
        return result
    def close(self):
        for _,g in self.groups:
            g.s.delete()

def bits(mask):
    return int.from_bytes(np.packbits(mask,bitorder='little').tobytes(),'little')

def run(item,limit):
    h,v,L,T,num=item
    q=dict(zip(ij,v))
    m=lambda x,y:q[tuple(sorted((x,y)))]
    cross=[(a,b) for a,b in product(range(3),repeat=2) for _ in range(m(L[a],T[b]))]
    A,B=[Side([m(g[a],g[b]) for a,b in combinations(range(3),2)],
              [e[j] for e in cross]) for j,g in enumerate((L,T))]
    master=Solver(name='m22')
    idx=[list(range(1,A.n+1)),list(range(A.n+1,A.n+B.n+1))]
    nv=A.n+B.n
    for row in idx:
        enc=CardEnc.equals(row,1,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,enc.nv)
        for cl in enc.clauses:
            master.add_clause(cl)
    rem=[(1<<B.n)-1 for _ in range(A.n)]
    def fixedblock(t):
        va,da=A.fixed(t[:15])
        vb,db=B.fixed(t[15:])
        if not va.any() or not vb.any():
            return
        good=np.empty(A.n,dtype=object)
        good.fill(bits(vb))
        def forbid(la,rb):
            la=va&la
            if la.any():
                mask=bits(vb&rb)
                if mask:
                    good[la]=good[la] & ~mask
        for e,c in product(range(h),range(4)):
            for x in range(R[c]):
                forbid(da[:,e,c]==x, db[:,e,c]<R[c]-x)
        for j,(e,f) in enumerate(A.pairs):
            forbid((da[:,e,3]==0)&(da[:,f,3]==0),B.adj[:,j])
            forbid(A.adj[:,j],(db[:,e,3]==0)&(db[:,f,3]==0))
        for i in np.flatnonzero(va):
            rem[i] &= ~int(good[i])
    count=0
    units=set()
    rects=0
    try:
        while master.solve():
            if monotonic()>limit:
                print("CUTOFF",h,v,"layouts",A.n,B.n,"tested",count,"pairs left",
                      sum(x.bit_count() for x in rem),flush=True)
                return False
            model=set(master.get_model())
            a,b=[next(i for i,x in enumerate(row) if x in model) for row in idx]
            if not (rem[a]>>b)&1:
                mask=rem[a]
                cl=[-idx[0][a]]
                while mask:
                    bit=mask&-mask
                    cl.append(idx[1][bit.bit_length()-1])
                    mask-=bit
                master.add_clause(cl)
                continue
            ga,gb=A.geoms[a],B.geoms[b]
            pa,pb=A.p[a],B.p[b]
            edges=ga.edges+[(15+x,15+y) for x,y in gb.edges]+[
                (int(x),15+int(y)) for x,y in zip(pa,pb)]
            d=dist(30,edges)
            assert d.max()<30 and np.all((d==1).sum(axis=1)==3)
            with Solver(name='m22',bootstrap_with=cnf(d)) as s:
                low=[-int(4*u+c+1) for u in tuple(pa)+tuple(pb+15) for c in (2,3)]
                away=[-(4*u+4) for u in range(15) if d[u,pa].min()<=1]
                uni=[int(4*u+1) for u in pa]+[int(4*(u+15)+2) for u in pb]
                for ass in (uni+away,uni,low+away,low,[]):
                    if s.solve(assumptions=ass):
                        mod=set(s.get_model())
                        t=tuple(next(c for c in range(4) if 4*u+c+1 in mod) for u in range(30))
                        break
                else:
                    proof(edges)
            assert all(t[u]!=t[w] or d[u,w]>R[t[u]] for u,w in combinations(range(30),2))
            count+=1
            fixedblock(t)
            assert not (rem[a]>>b)&1
            perm=rng.sample(range(6),6)
            gs=[rng.choice(D5) for _ in perm]
            fixedblock(tuple(t[5*perm[i]+gs[i][j]] for i in range(6) for j in range(5)))
            def clear(z,p,g):
                return np.array([[min((int(g.d[u,y]) for y in range(15) if z[y]==c),
                                      default=9) for c in range(4)] for u in p])
            ca,cb=clear(t[:15],pa,ga),clear(t[15:],pb,gb)
            assert np.all(ca+cb>=R)
            # Freeze only clearance lower bounds, not specific half colourings.
            for pref in ((1,1,1,2),(0,0,1,1)):
                ra=np.maximum(np.maximum(0,R-cb),np.minimum(np.minimum(R,ca),pref))
                rb=R-ra
                ra[:,3]=np.maximum(ra[:,3],ca[:,3]>0)
                rb[:,3]=np.maximum(rb[:,3],cb[:,3]>0)
                ls=A.supported(ra,cb[:,3]==0)
                rs=B.supported(rb,ca[:,3]==0)
                assert ls[a] and rs[b]
                block=~bits(rs)
                for i in np.flatnonzero(ls):
                    rem[i]&=block
                rects+=1
            for i,row in enumerate(rem):
                if not row and i not in units:
                    units.add(i)
                    master.add_clause([-idx[0][i]])
        assert not any(rem)
        print("MATCHING UNSAT cut",h,"quotient",v,"labelled",num,
              "layouts",A.n,B.n,"tested",count,"profile rectangles",rects,
              "elapsed",round(monotonic()-start,1),flush=True)
        return True
    finally:
        master.delete()
        A.close()
        B.close()

Q=census()
print("Census",sorted(Counter(x[0] for x in Q).items()),flush=True)
done=Counter()
total=0
for item in Q:
    if item[0]<7:
        continue
    if monotonic()>start+260 or not run(item,start+270):
        break
    done[item[0]]+=1
    total+=item[-1]
print("New quotient types exhausted",sorted(done.items()),"labelled total",total,flush=True)
```
