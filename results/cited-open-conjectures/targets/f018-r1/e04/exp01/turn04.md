```python
from functools import cache
from itertools import combinations
from collections import Counter, defaultdict
from heapq import heappush, heappop, heapify
from fractions import Fraction
import sympy as sp

@cache
def tris(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def geom(T):
    n=len(T);N=n+3;B=sp.zeros(n);bra=[]
    ix={x:i for i,x in enumerate(T)}
    boundary={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in ix or x in boundary for x in F): continue
        if all(x in ix for x in F): bra.append(tuple(ix[x] for x in F))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in ix and y in ix:
                i,j=ix[x],ix[y];B[i,j]+=1;B[j,i]-=1
    return B,bra
def info(T):
    B,bra=geom(T);n=len(T);U=tris(0,n+2)
    adj=[sum(1<<j for j in range(n) if B[i,j]) for i in range(n)]
    conn=[]
    for m in range(1,1<<n):
        seen=m&-m
        while True:
            new=seen
            for i in range(n):
                if seen>>i&1: new|=adj[i]&m
            if new==seen: break
            seen=new
        if seen==m: conn.append(m)
    P={x:sum(1<<i for i,y in enumerate(T) if cross(x,y)) for A in U for x in A}
    S={x:sum(1<<m for m in conn if m&p==m) for x,p in P.items()}
    systems=[]
    for A in U:
        h=0
        for x in A: h|=S[x]
        systems.append(h)
    return U,B,bra,systems

def hb(T,U,B,systems):
    n=len(T);I=B.inv()
    V=[tuple(map(int,I[:,j])) for j in range(n)]
    H={m:sum(1<<i for i,h in enumerate(systems) if h>>m&1) for m in range(1,1<<n)}
    signed=[(m,s) for m in H if H[m] for s in (1,-1)]
    cols=[tuple(s*(m>>i&1) for i in range(n)) for m,s in signed]+[tuple(-2*x for x in v) for v in V]
    primes=list(map(int,list(sp.primerange(2,500))[:len(cols)]))
    G=[(1,primes[i],-1 if i<len(signed) else i-len(signed),
        H[signed[i][0]] if i<len(signed) else (1<<len(U))-1,c) for i,c in enumerate(cols)]
    todo=set(range(n))
    while todo:
        r=min(todo,key=lambda i:(sum(z[4][i]>0 for z in G)*sum(z[4][i]<0 for z in G),i))
        todo.remove(r);heap=G[:];heapify(heap);seen={z[1] for z in G};kept={-1:[],0:[],1:[]}
        while heap:
            z=heappop(heap);deg,h,tag,host,c=z;val=c[r];s=(val>0)-(val<0)
            if any(h%a[1]==0 for a in kept[0]): continue
            if s and any(abs(a[4][r])<=abs(val) and h%a[1]==0 for a in kept[s]): continue
            kept[s].append(z)
            if s:
                for d2,h2,t2,H2,c2 in kept[-s]:
                    if tag>=0 and t2>=0 or not host&H2: continue
                    key=h*h2
                    if key not in seen:
                        seen.add(key);heappush(heap,(deg+d2,key,max(tag,t2),host&H2,tuple(a+b for a,b in zip(c,c2))))
        G=kept[0]
    bad=[]
    for deg,h,tag,host,c in G:
        if tag<0: continue
        q=h//primes[len(signed)+tag];L=[]
        for i,col in enumerate(signed):
            while q%primes[i]==0: q//=primes[i];L.append(col)
        assert q==1 and len(L)==deg-1
        sums={0}
        for m,s in L:
            w=s*sum(64**i for i in range(n) if m>>i&1);sums|={a+w for a in sums}
        v=sum(a*64**i for i,a in enumerate(V[tag]))
        if v not in sums: bad.append((tag,tuple(L),host))
    return V,bad

def arcdata(T,B):
    n=len(T);N=n+3;zero=(0,)*n;I=B.inv()
    E={x:{tuple(int(i==j) for j in range(n)):1} for i,x in enumerate(T)}
    for x in [(0,N-1)]+[(i,i+1) for i in range(N-1)]: E[x]={zero:1}
    def ex(x):
        if x not in E:
            a,c=x;i,(b,d)=next((i,y) for i,y in enumerate(T) if cross(x,y))
            key=lambda u,v:tuple(sorted((u,v)))
            D=Counter()
            for A,C in [(key(a,b),key(c,d)),(key(a,d),key(b,c))]:
                for f,u in ex(A).items():
                    for g,v in ex(C).items():
                        k=tuple(f[j]+g[j]-(i==j) for j in range(n));D[k]+=u*v
            E[x]=D
        return E[x]
    ar={}
    for x in combinations(range(N),2):
        terms=ex(x)
        assert set(terms.values())=={1}
        ht=[tuple(map(int,I*sp.Matrix(k))) for k in terms]
        low=tuple(map(min,zip(*ht)))
        g=tuple(map(int,B*sp.Matrix(low)))
        bits=[]
        for h in ht:
            w=tuple(a-b for a,b in zip(h,low));assert set(w)<={0,1}
            bits.append(sum(a<<i for i,a in enumerate(w)))
        assert 0 in bits
        ar[x]=(g,tuple(sorted(bits)))
    return ar

T=((0,2),(0,3),(0,5),(3,5))
U,B,bra,systems=info(T);n=len(T)
V,bad=hb(T,U,B,systems);ar=arcdata(T,B)
pack=lambda h:sum(a*64**i for i,a in enumerate(h))
bitpack=lambda m:sum(64**i for i in range(n) if m>>i&1)
vs=list(map(pack,V))
rows=defaultdict(set)
for j,L,H in bad:
    for i,A in enumerate(U):
        if not H>>i&1: continue
        cur={((),0)}
        for m,s in L:
            opts=[(x,bitpack(a)) for x in A for a in ar[x][1]
                  if (a&m)==(0 if s==1 else m) and (a^m) in ar[x][1]]
            assert opts
            cur={(tuple(sorted(xs+(x,))),h+a) for xs,h in cur for x,a in opts}
        for xs,h in cur: rows[xs].add((j,h+vs[j]))

def assess(rows):
    out=[None]*n;cnt=Counter();fail=0
    for xs,J in sorted(rows.items()):
        pol={0:1}
        for x in xs:
            new=defaultdict(int)
            for m in ar[x][1]:
                a=bitpack(m)
                for k,c in pol.items(): new[k+a]+=c
            pol=new
        for j,h in sorted(J):
            v=vs[j];l,m,r=(pol.get(h+e*v,0) for e in (-1,0,1))
            assert l*r>0
            cnt[j]+=1;fail+=int(m*m<l*r)
            z=(Fraction(m*m,l*r),xs,h,(l,m,r))
            if out[j] is None or z<out[j]: out[j]=z
    print('distinct rows',sorted(cnt.items()),'failures',fail)
    for j,z in enumerate(out):
        if z is None: continue
        ratio,xs,h,tr=z
        ht=tuple(h//64**i%64 for i in range(n))
        center=tuple(map(int,B*sp.Matrix(ht)+sum((sp.Matrix(ar[x][0]) for x in xs),sp.zeros(n,1))))
        print('direction',T[j],'ratio',ratio,'powers',sorted(Counter(xs).items()),'center',center,'triple',tr)
    return out

print('A4, all minimal nonsplits: one labeled copy per segment; every compatible host and context',flush=True)
out=assess(rows)
for k in (2,3,4):
    scaled=defaultdict(set)
    for j,(ratio,xs,h,tr) in enumerate(out):
        scaled[tuple(sorted(xs*k))].add((j,h*k))
    print('A4 scaled minimum realizations k =',k,flush=True)
    assess(scaled)
for i,A in enumerate(U):
    js=sorted({T[j] for j,L,H in bad if H>>i&1})
    if js: print('outstanding',A,js)

print('A6 branching orbit: triangle counts, nonorientable targets/systems, maximal system sizes',flush=True)
N=9
reps=sorted(t for t in tris(0,N-1) if t==canon(t,N) and geom(t)[1])
for i,T in enumerate(reps):
    U,B,bra,systems=info(T)
    turns=[[(1<<a)|(1<<b) for a,b in combinations(F,2)] for F in bra]
    unorient=[h for h in systems if any(all(h>>m&1 for m in tr) for tr in turns)]
    distinct=set(unorient)
    maxima=[h for h in distinct if not any(h!=k and h&k==h for k in distinct)]
    print(i,len(bra),len(unorient),len(distinct),len(maxima),
          sorted(Counter(h.bit_count() for h in maxima).items()),flush=True)
```
