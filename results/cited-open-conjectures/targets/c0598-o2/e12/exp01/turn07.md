```python
import ctypes as ct
import itertools
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path
import networkx as nx

codes = r"""MHCIIiRhTkXHuczG?
M@DJTMIjEc}cuOy??
M@DJTMIjEc}cuOS[?
M@DJTMIjEc}cuO_y?
M@DJTMIjEc}cuOPE?
M@DJTMksngZGy?d_?
M@DJTMksngZGy?Wa?
M@DJTMksngZGy??j?
M@DJTMksngZGy?d__
M@DJTMksngZGy??j_
M@DJTMIsfhZGy?SW_
M@DJTMksngZG_sFA_
MHDU[icyTcY?Gp@F_
M@DlKZS{Us\?Spd@?
M@DlKZS{Us\?SpAl?
M@DJTMIsfh\?SXHL?
M@DJTMIsfh\?SXHL_
MheA@GUAqWX_rARB?
M?TslrDye_]?{AIj?
M?TslrDye_]?@UIj_
M?TslrDye_]?HUIj_
M@TS[iWxNQK[j`Kf?
M@QlUfSwCoOgEDWB?
M@QlUfSwCo?{EDWB?
M@QlUfSwCoO{EDWB?
MdTCB?[WkBI?DxJb?
MdTCB?[WkBT_DxJa?
MdhIc@_WS@AkAwHq?
MdhIc@_WS@AkHqAf?""".split()

cpp=r'''
#include <algorithm>
using U=unsigned;
static int ix(U a){return __builtin_ctz(a);}
static bool path(const U*A,int i,U left,int k){
    U a=A[i]&left;
    if(k==1)return a;
    left&=~A[i];
    for(;a;a&=a-1)if(path(A,ix(a),left,k-1))return true;
    return false;
}
extern "C" int p6(const U*A,int n){
    U f=(1u<<n)-1;
    for(int i=0;i<n;++i)if(path(A,i,f^(1u<<i),5))return 1;
    return 0;
}
extern "C" void game(const U*A,int n,const U*exp,U*out){
    U C[20],S[20][20],B[20][20],M[20][20];
    for(int i=0;i<n;++i)C[i]=A[i]|(1u<<i);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)S[i][j]=16383&~(C[i]|C[j]);
    for(;;){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j)B[i][j]=exp[S[i][j]];
        for(int i=0;i<n;++i){
            std::copy(B[i],B[i]+n,M[i]);
            for(U b=A[i];b;b&=b-1){
                int k=ix(b);
                for(int j=0;j<n;++j)M[i][j]&=B[k][j];
            }
        }
        bool stable=true;
        for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
            U z=S[i][j];
            for(U b=C[j];z&&b;b&=b-1)z&=M[i][ix(b)];
            stable&=(z==S[i][j]);S[i][j]=S[j][i]=z;
        }
        if(stable)break;
    }
    for(int i=0;i<n;++i)std::copy(S[i],S[i]+n,out+i*n);
}
'''
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def analyze(g,idx):
    H=[sum(1<<j for j in g[i]) for i in range(14)]
    f=16383; v=14; x=15
    exp=[0]*(1<<14)
    for m in range(1,1<<14):
        b=m&-m
        exp[m]=exp[m-b]|b|H[b.bit_length()-1]
    E=(ct.c_uint*(1<<14))(*exp)
    def comps(m):
        while m:
            s=m&-m
            while (t:=m&exp[s])!=s:s=t
            yield s
            m^=s
    def hard(c):
        while c.bit_count()>=4:
            for i in bits(c):
                if any(not (H[i]&c&~(H[j]|1<<j)) for j in bits(H[i]&c)):
                    c^=1<<i
                    break
            else:
                return True
        return False
    def aug(ms,adj=0):
        A=H+[sum(1<<(x+j) for j in range(len(ms)))]+[m|1<<v for m in ms]
        for j,m in enumerate(ms):
            for i in bits(m):A[i]|=1<<(x+j)
        if adj:
            assert len(ms)==2
            A[x]|=1<<(x+1); A[x+1]|=1<<x
        return (ct.c_uint*len(A))(*A)
    def game(A):
        n=len(A)
        s=(ct.c_uint*(n*n))()
        lib.game(A,n,E,s)
        return lambda i,j:s[i*n+j]
    core=(ct.c_uint*14)(*H)
    assert nx.is_connected(g) and not lib.p6(core,14)
    assert all(H[i]&~(H[j]|1<<j) for i in range(14) for j in range(14) if i!=j)
    base=game(core)
    assert all(base(i,j) for i in range(14) for j in range(i+1))

    stats=Counter()
    single={}
    for m in range(1,f):
        size=m.bit_count()
        if size>10:continue
        if size==10 and not all((H[j]&(f^m)).bit_count()==2 for j in bits(f^m)):continue
        stats["enumerated"]+=1
        A=aug([m])
        if lib.p6(A,len(A)):continue
        stats["P6-free single"]+=1
        cs=tuple(c for c in comps(f^m) if hard(c))
        if not cs:continue
        stats["structural"]+=1
        stats["structural size ten"]+=size==10
        S=game(A)
        rs=S(v,v)&exp[S(x,x)]
        if rs:single[m]=(rs,S(x,x),cs)
    stats["live single"]=len(single)
    stats["single starts"]=sum(d[0].bit_count() for d in single.values())
    stats["cores with singles"]=bool(single)
    pair={}
    for a,b in itertools.combinations_with_replacement(single,2):
        common=single[a][0]&single[b][0]
        if not common:continue
        for e in (0,1):
            A=aug([a,b],e)
            if lib.p6(A,len(A)):continue
            S=game(A)
            rs=common&S(v,v)&exp[S(x,x+1)]
            if rs:
                pair[a,b,e]=rs
                stats["live pair "+("edge" if e else "nonedge")+(" same" if a==b else " different")]+=1

    # Store a relation from start r to possible first replies s after v,x,x.
    # An entry i is chosen after s, not before.
    W=defaultdict(list)
    for ms in itertools.combinations_with_replacement(single,3):
        a,b,d=ms
        common=pair.get((a,b,0),0)&pair.get((a,d,0),0)&pair.get((b,d,0),0)
        if not common:continue
        stats["compatible nonedge triples"]+=1
        queries=[]
        for j,m in enumerate(ms):
            y,z=ms[:j]+ms[j+1:]
            for c in single[m][2]:
                for i in bits(m&~(y|z)):
                    if H[i]&c:
                        for q in comps(c&~H[i]):
                            if y&q and z&q:queries.append((j,m,y,z,c,i,q))
        if not queries:continue
        A=aug(ms)
        if lib.p6(A,len(A)):continue
        stats["exit triples sent to game"]+=1
        S=game(A)
        common &= S(v,v)
        for j,m,y,z,c,i,q in queries:
            xx=x+j
            step1=c&S(xx,xx)&exp[q&S(xx,i)]
            starts=common&exp[step1]
            if starts:W[m,c,i].append((y,z,starts,step1))
    stats["nonempty witness records"]=sum(map(len,W.values()))

    def prune(shared_reply):
        active={m:s[0] for m,s in single.items()}
        hist=[]
        while True:
            hist.append((len(active),sum(s.bit_count() for s in active.values())))
            new={}
            for m,rs in active.items():
                kept=0
                for r in bits(rs):
                    for c in single[m][2]:
                        first=exp[1<<r]&c&single[m][1]
                        if not first:continue
                        for i in bits(m):
                            if not H[i]&c:continue
                            ss=0
                            for y,z,st,s1 in W[m,c,i]:
                                if (st&active.get(y,0)&active.get(z,0))>>r&1:ss|=s1
                            if shared_reply:first&=ss
                            elif not first&ss:first=0
                            if not first:break
                        if first:
                            kept|=1<<r
                            break
                if kept:new[m]=kept
            if new==active:return hist,active
            active=new
    hist,active=prune(False)
    hist2,active2=prune(True)
    stats["residual masks"]=len(active)
    stats["residual with fixed first reply"]=len(active2)
    print(idx,codes[idx-1],"structural",stats["structural"],"pruning",hist,
          "fixed first reply",hist2,"exit triples",stats["exit triples sent to game"],
          "survivors",active2,flush=True)
    if active2:
        print("RESIDUAL PAIRS",[(a,b,e,rs&active2[a]&active2[b]) for (a,b,e),rs in pair.items()
                                if a in active2 and b in active2 and rs&active2[a]&active2[b]],flush=True)
    return stats

with tempfile.TemporaryDirectory() as td:
    wd=Path(td)
    (wd/"g.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-shared","-fPIC",str(wd/"g.cpp"),"-o",str(wd/"g.so")],check=True)
    lib=ct.CDLL(str(wd/"g.so"))
    P=ct.POINTER(ct.c_uint)
    lib.p6.argtypes=[P,ct.c_int]
    lib.game.argtypes=[P,ct.c_int,P,P]
    lib.game.restype=None
    graphs=[nx.from_graph6_bytes(s.encode()) for s in codes]
    assert len(graphs)==29 and all(not nx.is_isomorphic(g,h) for g,h in itertools.combinations(graphs,2))
    print("verified distinct cores, max degrees",dict(Counter(max(dict(g.degree()).values()) for g in graphs)),flush=True)
    total=Counter()
    for i,g in enumerate(graphs,1):total.update(analyze(g,i))
    print("TOTAL",dict(sorted(total.items())))
```
