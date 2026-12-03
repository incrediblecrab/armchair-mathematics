```python
from itertools import combinations, product
from collections import Counter
import numpy as np

# Check directly which short-pair profiles the aggregate obstruction covers.
edges = list(combinations(range(16), 2))
idx = {e:i for i,e in enumerate(edges)}
def edge(x,y): return idx[tuple(sorted((x,y)))]
def perm(a,b):
    return [3*((i+a)%3)+(j+b)%3 for i,j in product(range(3),repeat=2)] + \
           [9+(i+a)%3 for i in range(3)] + [12+(j+b)%3 for j in range(3)] + [15]
V = {g:perm(*g) for g in product(range(3),repeat=2)}
G = {g:[edge(p[x],p[y]) for x,y in edges] for g,p in V.items()}
def members(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b
def mask(it): return sum(1<<j for j in it)
def trans(m,g): return mask(G[g][i] for i in members(m))
def cell_dirs(m):
    d=Counter()
    for e in members(m):
        x,y=edges[e]
        if y>=9: continue
        a,b=(y//3-x//3)%3,(y%3-x%3)%3
        d[min((a,b),((-a)%3,(-b)%3))]+=1
    return d
def short(axis):
    f=9+3*axis
    h,t=((0,1),(1,0)) if axis==0 else ((1,0),(0,1))
    fixed={15,f,f+1,f+2}
    base=mask(edge(x,y) for x,y in [(15,f+1),(15,f+2),(f,f+1),(f,f+2)])
    free=range(16)
    target=sum(2<<(4*x) for x in free if x not in fixed)
    orbs={}
    for i,(x,y) in enumerate(edges):
        if x in fixed or y in fixed: continue
        j=G[h][i]
        m=mask({i,j,G[h][j]})
        assert m.bit_count()==3
        orbs[m]=sum((1<<(4*x))+(1<<(4*y)) for k in members(m) for x,y in [edges[k]])
    ans=[]
    deg=0
    for four in combinations(orbs,4):
        if sum(orbs[m] for m in four)!=target: continue
        deg+=1
        m=base|sum(four)
        n=trans(m,t)
        if (m&n).bit_count()!=2: continue
        dirs=cell_dirs(m)
        assert sorted(dirs.values())==[3,3]
        counts=Counter()
        for i in members(m^base):
            x,y=edges[i]
            if y>=9:
                assert x<9 and (12<=y<15 if axis==0 else 9<=y<12)
                counts[((x%3-y+12) if axis==0 else (x//3-y+9))%3]+=1
        assert sorted(counts.values())==[3,3]
        ans.append(((m,n,trans(n,t)),frozenset(dirs)))
    return deg,ans
nr,R=short(0)
nc,C=short(1)
joint=Counter()
for (r,d),(c,e) in product(R,C):
    joint[d==e,all((r[0]&m).bit_count()==2 for m in c)]+=1
print("short degree/intersection survivors R,C:",(nr,len(R)),(nc,len(C)))
print("equal two cell directions / compatible, counts:",dict(joint),flush=True)
assert joint[True,True]==5589 and not joint[False,True]

# Strengthen the linear certificate: in addition to off-diagonal Gram
# identities modulo 4, use both diagonal identities modulo 8. They too
# are LINEAR in D mod 2 when the signed orbit sums are Y=A-2D.
c=np.array([1,3,3,3,3,9]+[9]*11)
r=np.array([1,3,3,9,3,3]+[9]*11)
w=9//c
B=np.array([
 [1,3,3,0,0,9,0,0,0,0,0,0,0,0,0,0,0],
 [1,1,0,2,0,0,0,0,0,0,3,3,3,0,0,0,3],
 [1,0,1,0,2,0,0,0,0,0,0,0,0,3,3,3,3],
 [1,0,0,0,0,1,2,2,2,2,1,1,1,1,1,1,0],
 [0,2,0,2,0,0,3,3,0,0,0,0,0,3,3,0,0],
 [0,0,2,0,2,0,3,3,0,0,3,3,0,0,0,0,0]])
P=np.array([
 [1,3,3,0,0,9,0,0,0,0,0,0,0,0,0,0,0],
 [1,-1,0,0,0,0,0,0,0,0,3,3,3,0,0,0,3],
 [1,0,-1,0,0,0,0,0,0,0,0,0,0,3,3,3,-3],
 [1,0,0,0,0,-1,0,0,0,0,-1,-1,-1,-1,-1,-1,0]])
T=14*np.diag(c)+2*np.outer(c,c)-B.T@(r[:6,None]*B)
assert not np.any(T%9)
T//=9
types=[(0,0),(0,1),(0,1),(0,2),(1,0),(1,0),(2,0),(1,1),(1,1),(2,2),(2,2)]
H=np.array([[0,int(i==0),int(j==0),int(i==1),int(j==1),2-int(i==0)-int(j==0)] for i,j in types])
def key(a): return tuple(map(int,a))
def domain(j):
    u,v,p,q=map(int,T[1:5,j])
    total=int(16*c[j]-r[:6]@B[:,j])//9
    norm=int(T[j,j])
    out=[]
    for m in range(1+min(total,int(norm**0.5))):
        for b in range(1+min(p,q)):
            a,k=q-b,p-b
            e,f,d=u-m-a,v-m-k,total-u-v+m-b
            if min(e,f,d)<0: continue
            for i,l,n,t in product(range(a+1),range(k+1),range(b+1),range(d+1)):
                x=(m,i,a-i,e,l,k-l,f,n,b-n,t,d-t)
                if sum(z*z for z in x)==norm: out.append(x)
    return np.array(out)
D={j:domain(j) for j in range(6,17)}
def families(g,j,need):
    left=D[j][D[j]@g==T[j,16]]
    last={key(z) for z in D[j+2] if z@g==T[j+2,16]}
    for x,y in combinations(left,2):
        if x@y!=T[j,j+1]: continue
        z=need-x-y
        if key(z) in last and x@z==T[j,j+2] and y@z==T[j+1,j+2]:
            yield np.stack((x,y,z))
def profiles():
    for g in D[16]:
        if any(g[i]>g[j] for i,j in [(1,2),(4,5),(7,8),(9,10)]): continue
        E=families(g,10,6-H[:,1]-2*H[:,3]-g)
        F=families(g,13,6-H[:,2]-2*H[:,4]-g)
        for e,f in product(E,F):
            if not np.array_equal(e@f.T,T[10:13,13:16]): continue
            tail=np.vstack((e,f,g))
            A=D[6][np.all(D[6]@tail.T==T[6,10:],axis=1)]
            Z=D[8][np.all(D[8]@tail.T==T[8,10:],axis=1)]
            need=2+H[:,1]+H[:,2]+H[:,3]+H[:,4]+g
            for x,y in combinations(A,2):
                if x@y!=T[6,7]: continue
                for z,t in combinations(Z,2):
                    if z@t!=T[8,9] or not np.array_equal(x+y+z+t,need): continue
                    X=np.column_stack((H,x,y,z,t,tail.T))
                    if np.array_equal(X.T@X,T): yield np.vstack((B,X))

def rank(vs):
    base={}
    for v in vs:
        while v:
            k=v.bit_length()
            if k not in base:
                base[k]=v
                break
            v^=base[k]
    return len(base)
def ranks(eq): return rank(v>>1 for v in eq),rank(eq)
hist=[Counter() for _ in range(4)]
for A in profiles():
    flags={tuple(ij):1<<(n+1) for n,ij in enumerate(zip(*np.nonzero(A)))}
    eq=[]
    for i,k in combinations(range(17),2):
        a=b=1
        for j in range(17):
            if A[i,j]%2: a^=flags.get((k,j),0)
            if A[k,j]%2: a^=flags.get((i,j),0)
            if A[j,i]%2: b^=flags.get((j,k),0)
            if A[j,k]%2: b^=flags.get((j,i),0)
        eq.extend((a,b))
    hist[0][ranks(eq)]+=1
    for i in range(17):
        rr=int((A[i]**2)@w-16*(9//r[i]))
        cc=int((A[:,i]**2)@r-16*c[i])
        assert rr%4==cc%4==0
        a,b=(rr//4)%2,(cc//4)%2
        for j in range(17):
            if A[i,j]%2==0: a^=flags.get((i,j),0)
            if A[j,i]%2==0: b^=flags.get((j,i),0)
        eq.extend((a,b))
    hist[1][ranks(eq)]+=1
    for i in range(4):
        for j in range(17):
            if A[i,j]:
                eq.append(flags[i,j] | (int(A[i,j]-P[i,j])//2%2))
    hist[2][ranks(eq)]+=1
    # In a short seed the order-three stabilizer is transitive on
    # each nonfixed triple of edges, so its signed sum must be +3 or -3.
    # This alone does not determine D mod 2. But on the fixed 4-cycle
    # the two u-edges have opposite signs and the two same-label edges
    # have equal signs, in the chosen pencil orientation.
    for i,j,val in [(4,1,1),(4,3,0),(5,2,1),(5,4,0)]:
        eq.append(flags[i,j]|val)
    hist[3][ranks(eq)]+=1
for label,h in zip(["offdiag mod4","plus diagonal mod8","plus pencil gauge","plus short fixed-cycle parity"],hist):
    print(label,":",dict(sorted(h.items())),"consistent",sum(v for (a,b),v in h.items() if a==b))
```
