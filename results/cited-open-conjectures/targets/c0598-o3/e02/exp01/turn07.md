```python
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def decode(s):
    g = nx.from_graph6_bytes(s.encode())
    assert nx.is_connected(g)
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def attach(H,A):
    n=len(H)
    return tuple(z|(((A>>i)&1)<<n) for i,z in enumerate(H))+(A,)

def pathcounts(H,starts=None):
    counts=[0]*6
    rules=set()
    def dfs(v,a,used,blocked,d):
        counts[d-1]+=1
        if d==4:
            rules.add((a,used^a))
        if d<6:
            for w in bits(H[v]&~blocked):
                dfs(w,a,used|(1<<w),blocked|H[v]|(1<<v),d+1)
    for i in (range(len(H)) if starts is None else starts):
        dfs(i,1<<i,1<<i,0,1)
    return counts,rules

def maximal_B(n,rules):
    U=(1<<n)-1
    assert len({a for a,t in rules})==n
    table=(1<<(U+1))-1
    yes=[(table//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    good=table^(1<<U)
    for a,t in rules:
        bad=table^yes[a.bit_length()-1]
        for j in bits(t):
            bad &= yes[j]
        good &= ~bad
    a=np.unpackbits(np.frombuffer(good.to_bytes((U+1)//8,"little"),dtype=np.uint8),
                    bitorder="little")
    M=[]
    for b in sorted(map(int,np.flatnonzero(a)),key=int.bit_count,reverse=True):
        if not any((b&~c)==0 for c in M):
            M.append(b)
    return M

def game(C,rob,k,own_capture):
    # C = open cop movement graph. In the pessimistic fiber game, a
    # hunter gets no capture credit in its own fiber. Both cops move.
    n=len(C)
    nr=len(rob)
    F=(1<<nr)-1
    cl=[a|(1<<i) for i,a in enumerate(C)]
    near=np.array(cl if own_capture else C,dtype=np.uint64)
    lists=[list(bits(z)) for z in cl]
    D=max(map(len,lists))
    nb=np.array([v+[v[0]]*(D-len(v)) for v in lists],dtype=np.intp)
    tabs=[]
    for h in range(0,nr,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z
            j=h+b.bit_length()-1
            tab[z]=tab[z^b]|((rob[j]|(1<<j))&F if j<nr else 0)
        tabs.append(np.array(tab,dtype=np.uint64))
    safe=np.full((n,)*k,F,dtype=np.uint64)
    for i in range(k):
        dims=[1]*k
        dims[i]=n
        safe &= ~near.reshape(dims)
    E=safe.copy()
    hist=[sum(int(z).bit_count() for z in E.flat)]
    while True:
        reply=np.zeros_like(E)
        for h,t in enumerate(tabs):
            reply |= t[(E>>(8*h))&255]
        for j in range(k):
            reply=np.bitwise_and.reduce(np.take(reply,nb,axis=j),axis=j+1)
        new=safe&reply
        if np.array_equal(new,E):
            assert not E.any() or np.all(E)
            return hist
        E=new
        hist.append(sum(int(z).bit_count() for z in E.flat))

def triple(H,A):
    n=len(H)
    K=tuple(sum(H[i%n]<<(j*n) for j in range(3)) for i in range(3*n))
    S=sum(A<<(j*n) for j in range(3))
    return K,attach(K,S)

seeds=[
    'I?LRCecq?', 'Or`HOm@OhHBBEGHCgPSAJ', 'NWdPWEDQP`eGQH`D?PW',
    'M`hWGUQWZCQHAI@D_', 'MDWWKTQGXCIHaI@D_', 'LIkGhJBp@CaIAJ',
    'KrCiSMGPHDAJ', 'MD[WKTQGXCIHaI@D_', 'LI{GhJBp@CaIAJ',
    'KvCiSMGPHDAJ', 'K~CiSMGPHDAJ',
    'QI{GhJBp@CaIAJDIAtGhQDIWSgO','QI{GhJBp@CaIAJDIAtGlRDi?SgO',
    'QI{GhJBp@CaIAJDiAdGhPDiSSh?','Q~CiSMGPHDAJWWISDiHQaISWhOO',
    'Q~CiSMGPHDAJWWISDiHYbJS?hOO','Q~CiSMGPHDAJWWJSDIHQ`JSShP?'
]
total=Counter()
candidates=[]
slow=None
for text in seeds:
    H=decode(text)
    n=len(H)
    pc,rules=pathcounts(H)
    assert not pc[-1]
    Ms=maximal_B(n,rules)
    stats=Counter()
    for B in Ms:
        A=((1<<n)-1)^B
        J=attach(H,A)
        assert not pathcounts(J,[n])[0][4]
        h=game(J,H,2,False)
        if h[-1]:
            j6=pathcounts(J)[0][-1]
            stats["abstract evasion, quotient has P6" if j6 else
                  "abstract evasion, quotient P6-free"]+=1
            candidates.append((bool(j6),n,text,A,h,j6))
        else:
            stats["win in "+str(len(h)-1)+" deletion rounds"]+=1
            if slow is None or len(h)>len(slow[-1]):
                slow=(text,A,h)
    total.update(stats)
    print(text,"maximal B",len(Ms),"both cops mobile, no own-fiber credit:",
          dict(stats),flush=True)
print("totals",dict(total),"slowest win (quotient,A,remaining states)",slow,
      "abstract failures",len(candidates),flush=True)

for _,n,text,A,h,j6 in sorted(candidates)[:3]:
    H=decode(text)
    K,J=triple(H,A)
    exact=game(J,K,2,True)
    rooted=pathcounts(J,[len(K)])[0]
    pcK=pathcounts(K)[0]
    pcJ=pathcounts(J)[0]
    assert not rooted[4] and not pcK[-1] and bool(pcJ[-1])==bool(j6)
    print("triple independent blow-up",text,"A",list(bits(A)),
          "quotient evasion history",h,"actual restricted two-cop history",exact,
          "core,extension,root-start ordered paths",pcK,pcJ,rooted,flush=True)
    if exact[-1] and not pcJ[-1]:
        print("unrestricted three-cop history for identical extension:",
              game(J,J,3,True),flush=True)
```
