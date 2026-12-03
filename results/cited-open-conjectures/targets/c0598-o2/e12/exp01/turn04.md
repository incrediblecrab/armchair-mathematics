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
MheA@GUAqWX_rARB?""".split()
tmp = tempfile.TemporaryDirectory()
wd = Path(tmp.name)
cpp = r'''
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
    U f=16383,C[20],S[20][20],B[20][20],M[20][20];
    for(int i=0;i<n;++i)C[i]=A[i]|(1u<<i);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j)S[i][j]=f&~(C[i]|C[j]);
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
(wd/"s.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-shared","-fPIC",str(wd/"s.cpp"),"-o",str(wd/"s.so")], check=True)
lib=ct.CDLL(str(wd/"s.so"))
P=ct.POINTER(ct.c_uint)
lib.p6.argtypes=[P,ct.c_int]
lib.game.argtypes=[P,ct.c_int,P,P]
lib.game.restype=None

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def analyze(code):
    g=nx.from_graph6_bytes(code.encode())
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
            for i in bits(m): A[i]|=1<<(x+j)
        if adj:
            assert len(ms)==2
            A[x]|=1<<(x+1); A[x+1]|=1<<x
        return (ct.c_uint*len(A))(*A)
    def game(A):
        n=len(A)
        s=(ct.c_uint*(n*n))()
        lib.game(A,n,E,s)
        return lambda i,j:s[i*n+j]
    # Mark all restrictions which produce v,x,i,j,k,l as an induced P6.
    ok=bytearray([1])*(1<<14)
    for i in range(14):
        for j in bits(H[i]):
            for k in bits(H[j]&~(H[i]|1<<i)):
                for l in bits(H[k]&~(H[i]|H[j]|1<<i|1<<j)):
                    rest=f^(1<<i|1<<j|1<<k|1<<l)
                    b=rest
                    while True:
                        ok[b|1<<i]=0
                        if not b:break
                        b=(b-1)&rest
    single={}; structural=0; size10=0
    for m in range(1,f):
        if not ok[m] or m.bit_count()>10:continue
        cs=[c for c in comps(f^m) if hard(c)]
        if not cs:continue
        if m.bit_count()==10:
            assert all((H[j]&cs[0]).bit_count()==2 for j in bits(cs[0]))
        A=aug([m])
        if lib.p6(A,len(A)):continue
        structural+=1
        size10+=m.bit_count()==10
        S=game(A)
        rs=S(v,v)&exp[S(x,x)]
        if rs:single[m]=(rs,S(x,x),cs)
    pair={}
    for a,b in itertools.combinations_with_replacement(single,2):
        common=single[a][0]&single[b][0]
        if not common:continue
        for e in (0,1):
            A=aug([a,b],e)
            if lib.p6(A,len(A)):continue
            S=game(A)
            rs=common&S(v,v)&exp[S(x,x+1)]
            if rs:pair[a,b,e]=rs
    W=defaultdict(list)
    trip=0
    for ms in itertools.combinations_with_replacement(single,3):
        a,b,d=ms
        common=pair.get((a,b,0),0)&pair.get((a,d,0),0)&pair.get((b,d,0),0)
        if not common:continue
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
        trip+=1
        S=game(A);common &= S(v,v)
        for j,m,y,z,c,i,q in queries:
            xx=x+j
            step1=c&S(xx,xx)&exp[q&S(xx,i)]
            rs=common&exp[step1]
            if rs:W[m,c,i].append((y,z,rs))
    active={m:s[0] for m,s in single.items()}
    hist=[]
    while True:
        hist.append((len(active),sum(s.bit_count() for s in active.values())))
        new={}
        for m,rs in active.items():
            kept=0
            for c in single[m][2]:
                cr=rs&exp[c&single[m][1]]
                for i in bits(m):
                    if H[i]&c:
                        ir=0
                        for y,z,st in W[m,c,i]:
                            ir|=st&active.get(y,0)&active.get(z,0)
                        cr&=ir
                        if not cr:break
                kept|=cr
            if kept:new[m]=kept
        if new==active:break
        active=new
    counts=[sum(1 for a,b,z in pair if (a==b)==same and z==e)
            for e in (0,1) for same in (True,False)]
    print(code,structural,size10,counts,trip,hist,active,flush=True)
    return [structural,size10,*counts,trip,*hist[0],*hist[-1]]
print("core | structural singles | size ten | pair counts: nonedge same/different, edge same/different | exit triples | pruning (masks,starts) | survivors")
totals=list(map(sum,zip(*(analyze(s) for s in codes))))
print("TOTAL",totals)
tmp.cleanup()
```
