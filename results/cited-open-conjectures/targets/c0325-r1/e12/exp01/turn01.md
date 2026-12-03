```python
from pathlib import Path
import tempfile
w = Path(tempfile.mkdtemp(prefix="anchor811_",dir=".")).resolve()
print("workspace",w)
(w/"types.py").write_text(r'''
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import defaultdict, Counter

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t

def secants(n,T):
    uncovered={ (1<<i)|(1<<j) for i in range(n) for j in range(i)}
    for m in T:
        for i,j in combinations(bits(m),2):
            uncovered.remove((1<<i)|(1<<j))
    return tuple(sorted((*T,*uncovered)))

def packs(lines):
    yield ()
    def rec(k,used,t):
        for j in range(k,len(lines)):
            m=lines[j]
            if not (m & used):
                nt=t+(m,)
                yield nt
                yield from rec(j+1,used|m,nt)
    yield from rec(0,0,())

def perms(n,T):
    # Refine the red points by multisets of colored incident large lines.
    c=[0]*n
    while True:
        sig=[(c[i],tuple(sorted(tuple(sorted(c[j] for j in bits(m)))
                              for m in T if m>>i&1))) for i in range(n)]
        s={v:j for j,v in enumerate(sorted(set(sig)))}
        d=[s[x] for x in sig]
        if d==c: break
        c=d
    groups=[tuple(i for i in range(n) if c[i]==j) for j in sorted(set(c))]
    flat=sum(groups,())
    for pp in product(*(permutations(g) for g in groups)):
        # map original point to its new index
        p=[0]*n
        for j,i in enumerate(sum(pp,())): p[i]=j
        yield tuple(p)

def image(m,p):
    return sum(1<<p[i] for i in bits(m))
def canon(n,T):
    if not T: return ()
    return min(tuple(sorted(image(m,p) for m in T)) for p in perms(n,T))
def autom(n,T):
    base=next(perms(n,T))
    inv={j:i for i,j in enumerate(base)}
    ans=[]
    for q in perms(n,T):
        p=tuple(inv[j] for j in q)
        if all(image(m,p) in T for m in T): ans.append(p)
    return ans

def redtypes():
    types={()}
    for n in range(2,8):
        new=set()
        for T in types:
            L=secants(n,T); A=autom(n,T)
            seen=set()
            # Faster in highly symmetric cases: compute orbits only once.
            for H in packs(L):
                if H in seen: continue
                seen.update(tuple(sorted(image(m,p) for m in H)) for p in A)
                U=tuple(m for m in T if m not in H)+tuple(m|1<<n for m in H)
                new.add(canon(n+1,U))
        types=new
        print("red types",n+1,len(types),flush=True)
    return sorted(types)

def parts(n,k):
    if n==0: yield ()
    for d in range(min(n,k),0,-1):
        for t in parts(n-d,d): yield (d,)+t

def complete_groups(n,H):
    used=sum(H)
    return tuple(sorted((*H,*(1<<i for i in bits(((1<<n)-1)^used)))))

def marked(T):
    L=secants(8,T); A=autom(8,T)
    seen=set()
    maps=[{m:image(m,p) for m in L} for p in A]
    for H in packs(L):
        if H in seen: continue
        seen.update(tuple(sorted(mp[m] for m in H)) for mp in maps)
        S=tuple(m for m in L if m not in H)
        if len(S)>=11: yield complete_groups(8,H),S

C=lambda d:d*(d-1)//2
@lru_cache(None)
def offparts(v,k):
    if v==0: return [()]
    if k<2: return []
    return offparts(v,k-1)+([(k,)+t for t in offparts(v-C(k),k)] if v>=C(k) else [])

def blueprofiles():
    ans=[]
    for g in parts(11,11):
        for d in offparts(55-sum(map(C,g)),min(len(g),8+1,11)):
            if len(d)<8 or sum(d)>88-22: continue
            # At any exterior red, one blue off-pencil line meets any pencil group at most once.
            # Each nonsingleton secant needs a red owner; a blue owns a red pair
            # disjoint from all red owners of blue secants incident with it.
            if sum(d)>11*6: continue
            if any(sum(max(0,k-(len(g)-h)) for k in d)>sum(g[:h])*6
                   for h in range(1,len(g)+1)): continue
            ans.append((g,d))
    return ans

def fits(g,s,G,d):
    if max(s)>len(g) or max(d)>len(G): return False
    if sum(s)>8*9 or sum(d)>11*6: return False
    ords=88-sum(s)-sum(d)
    if ords<0: return False
    if max(g+G)==1: return False
    h=Counter(k+1 for k in g+G+s+d)
    h[2]+=ords
    if sum((3-i)*v for i,v in h.items())<3: return False
    if 4*h[2]+3*h[3]<80+sum(4*(i-4)*v for i,v in h.items() if i>=5): return False
    return True

if __name__=="__main__":
    import pickle, time
    from pathlib import Path
    root=Path(__file__).parent
    t=time.monotonic()
    T=redtypes()
    pickle.dump(T,open(root/"red.pkl","wb"))
    bp=blueprofiles()
    print("blue profiles",len(bp),flush=True)
    cache={}; red=[]; raw=0
    for a in T:
        for P,S in marked(a):
            raw+=1
            g=tuple(sorted((m.bit_count() for m in P),reverse=True))
            s=tuple(sorted((m.bit_count() for m in S),reverse=True))
            if (g,s) not in cache: cache[g,s]=tuple((G,d) for G,d in bp if fits(g,s,G,d))
            if cache[g,s]: red.append((a,P,S))
    pickle.dump((red,cache),open(root/"marked.pkl","wb"))
    print("marked >=11",raw,"passing",len(red),"nonempty profile buckets",sum(bool(v) for v in cache.values()),"paired profiles",sum(map(len,cache.values())))
    print("marked counts by |S|",sorted(Counter(len(S) for a,P,S in red).items()),"seconds",round(time.monotonic()-t,1))
''')
import subprocess,sys
subprocess.run([sys.executable,str(w/"types.py")],check=True)
```
