```python
from pathlib import Path
src = r'''
from functools import cache
from itertools import combinations, product
from collections import Counter, defaultdict
from heapq import heappush, heappop, heapify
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
    boundary=((0,N-1),)+tuple((i,i+1) for i in range(N-1))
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
    return U,B,bra,P,S,systems

# Simultaneous Hilbert completion; only joint host triangulations survive.
def hb(T, U, B, systems):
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
    bad=[];nums=Counter()
    for deg,h,tag,host,c in G:
        if tag<0: continue
        q=h//primes[len(signed)+tag];L=[]
        for i,col in enumerate(signed):
            while q%primes[i]==0: q//=primes[i];L.append(col)
        assert q==1 and len(L)==deg-1
        base=2*deg+3
        pack=lambda v:sum(a*base**i for i,a in enumerate(v))
        sums={0}
        for m,s in L:
            w=pack([s*(m>>i&1) for i in range(n)]);sums|={a+w for a in sums}
        split=pack(V[tag]) in sums
        nums[tag,split]+=1
        if not split: bad.append((tag,tuple(L),host))
    return V,bad,nums

def arcdata(T,B):
    n=len(T);N=n+3;zero=(0,)*n;I=B.inv()
    E={x:{tuple(int(i==j) for j in range(n)):1} for i,x in enumerate(T)}
    for x in [(0,N-1)]+[(i,i+1) for i in range(N-1)]: E[x]={zero:1}
    def ex(x):
        if x not in E:
            a,c=x;i,y=next((i,y) for i,y in enumerate(T) if cross(x,y));b,d=y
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
def pack(h,base=64): return sum(x*base**i for i,x in enumerate(h))
def bitpack(m,n,base=64): return pack([(m>>i)&1 for i in range(n)],base)
def unpack(h,n,base=64): return tuple(h//base**i%base for i in range(n))

def realize(T,U,V,bad,ar):
    n=len(T);rows=set()
    for j,L,H in bad:
        for i,A in enumerate(U):
            if not H>>i&1: continue
            cur={((),0)}
            for m,s in L:
                opts=[]
                for x in A:
                    masks=ar[x][1]
                    for a in masks:
                        if ((a&m==0) if s==1 else (a&m==m)) and a^m in masks:
                            opts.append((x,bitpack(a,n)))
                assert opts
                cur={(tuple(sorted(xs+(x,))),h+a) for xs,h in cur for x,a in opts}
            rows.update((j,xs,h+pack(V[j])) for xs,h in cur)
    return rows

def assess(T,B,V,ar,rows,base=64):
    from fractions import Fraction
    n=len(T);ab={x:[bitpack(m,n,base) for m in ar[x][1]] for x in ar}
    grouped=defaultdict(list)
    for j,xs,h in rows: grouped[xs].append((j,h))
    out=[None]*n;cnt=Counter();fail=[]
    for xs,J in grouped.items():
        pol={0:1}
        for x in xs:
            new=defaultdict(int)
            for a in ab[x]:
                for k,c in pol.items(): new[k+a]+=c
            pol=new
        for j,h in J:
            v=pack(V[j],base)
            l,m,r=(pol.get(h+e*v,0) for e in (-1,0,1))
            assert l*r>0
            cnt[j]+=1
            ratio=Fraction(m*m,l*r)
            if out[j] is None or ratio<out[j][0] or ratio==out[j][0] and (xs,h)<out[j][1:3]:
                out[j]=(ratio,xs,h,(l,m,r))
            if ratio<1: fail.append((j,xs,h,(l,m,r)))
    return out,cnt,fail

def describe(T,B,ar,result,base=64):
    for j,z in enumerate(result):
        if z is None: continue
        ratio,xs,h,tr=z
        center=tuple(map(int,B*sp.Matrix(unpack(h,len(T),base))+sum((sp.Matrix(ar[x][0]) for x in xs),sp.zeros(len(T),1))))
        print('direction',T[j],'ratio',ratio,'powers',sorted(Counter(xs).items()),'Laurent center',center,'triple',tr)
'''
Path("fiber_exp_v2.py").write_text(src)
from fiber_exp_v2 import *
T=((0,2),(0,3),(0,5),(3,5))
U,B,bra,P,S,sys=info(T)
V,bad,nums=hb(T,U,B,sys)
ar=arcdata(T,B)
rows=realize(T,U,V,bad,ar)
out,cnt,fail=assess(T,B,V,ar,rows)
print('A4 all minimal nonsplittings, all labeled-copy hosts and all ideal contexts, deduplicated:')
print('distinct directions/monomials/centers',len(rows),'by direction',dict(cnt),'failures',len(fail))
describe(T,B,ar,out)
print('A4 outstanding host targets and directions:')
for i,A in enumerate(U):
    js=sorted({T[j] for j,L,H in bad if H>>i&1})
    if js: print(A,js)
print('A6 branch transition screen: id, internal triangles, nonorientable targets, distinct nonorientable systems, maximal systems, maximal column counts')
N=9;reps=sorted({canon(t,N) for t in tris(0,N-1) if geom(t)[1]})
for i,T in enumerate(reps):
    U,B,bra,P,S,ss=info(T)
    turn=[[ (1<<a)|(1<<b) for a,b in combinations(F,2)] for F in bra]
    badsys=[h for h in ss if any(all(h>>m&1 for m in tr) for tr in turn)]
    distinct=set(badsys)
    maxima=[h for h in distinct if not any(h!=k and h&k==h for k in distinct)]
    print(i,len(bra),len(badsys),len(distinct),len(maxima),dict(Counter(h.bit_count() for h in maxima)))
```
