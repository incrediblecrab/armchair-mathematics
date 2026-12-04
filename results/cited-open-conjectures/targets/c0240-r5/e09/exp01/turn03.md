```python
import itertools
import math
import subprocess
import tempfile
import time
import hashlib
import zlib
import base64
from pathlib import Path
from collections import Counter
import numpy as np

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="basis33-", dir=".")).resolve()
m = np.arange(2048, dtype=np.uint16)
pc = np.array([i.bit_count() for i in range(2048)], dtype=np.uint8)
acts = []
for u in range(1, 11):
    for v in range(11):
        g = np.zeros_like(m)
        for x in range(11):
            g |= ((m >> x) & 1) << ((u*x + v) % 11)
        acts.append(g)
acts = np.stack(acts)
unseen = set(range(2048))
O = []
while unseen:
    o = np.unique(acts[:, min(unseen)])
    unseen.difference_update(map(int, o))
    O.append(o)
O.sort(key=lambda o: (-len(o), int(o[0])))
P = [np.searchsorted(o, acts[:, o]).astype(np.int16) for o in O]
N = [np.nonzero(p.T == 0)[1].reshape(len(o), -1) for p, o in zip(P, O)]
W = [int(pc[o[0]]) for o in O]
corr = np.empty((11, 2048, 2048), dtype=np.uint8)
for h in range(11):
    r = ((m << h) | (m >> (11-h))) & 2047
    corr[h] = pc[m[:, None] & r[None, :]]
pw = np.array([1 << i for i in range(17)], dtype=np.int32)
nat = np.zeros((3, 2048), dtype=np.uint64)
for t in range(33):
    nat[t % 3] |= ((m >> (t % 11)) & 1).astype(np.uint64) << t
tot = [0]*17
surv = {}
for ty in itertools.combinations_with_replacement(range(len(O)), 3):
    i,j,l = ty
    k = sum(W[z] for z in ty)
    if k > 16:
        continue
    a,bs,cs = [O[z] for z in ty]
    nb,nc = len(bs),len(cs)
    ix = (0, np.arange(nb)[:,None], np.arange(nc)[None,:])
    orig = ix[1]*nc + ix[2]
    ok = np.ones((nb,nc), bool)
    stab = np.zeros((nb,nc), np.int16)
    for x,y,z in itertools.permutations(range(3)):
        if (ty[x],ty[y],ty[z]) != ty:
            continue
        for q in range(N[i].shape[1]):
            g = N[i][ix[x],q]
            im = P[j][g,ix[y]]*nc + P[l][g,ix[z]]
            ok &= im >= orig
            stab += im == orig
    ib,ic = np.nonzero(ok)
    s = stab[ib,ic].astype(np.int64)
    assert np.all(s > 0) and np.all(660 % s == 0)
    tot[k] += int((660//s).sum())
    A,B,C = int(a[0]),bs[ib],cs[ic]
    sc = 1 << k
    acc = np.full(len(s),sc,np.int32)
    per = np.ones(len(s),np.int32)
    for h in range(1,6):
        w = corr[h,A,A]+corr[h,B,B]+corr[h,C,C]
        acc += 2*pw[w]
        per += 2*(w == k)
    for h in range(11):
        w = corr[h,A,C]+corr[h,B,A]+corr[h,C,B]
        acc += 2*pw[w]
        per += 2*(w == k)
    assert np.all(acc % per == 0)
    hs = acc//per-sc
    keep = 3*hs > 2*sc
    masks = nat[0,A] | nat[1,B[keep]] | nat[2,C[keep]]
    surv.update(zip(map(int,masks), map(int,hs[keep])))
assert tot == [math.comb(33,k) for k in range(17)] and len(surv) == 13498
print("Regenerated all 13498 survivors in", round(time.monotonic()-start,2), "s", flush=True)

src = r"""
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using L=uint64_t;
struct RNG {
    L s;
    U next(){ s^=s>>12;s^=s<<25;s^=s>>27;return (s*2685821657736338717ULL)>>32; }
    int pick(int n){return next()%n;}
};
int top(U x){return 31-__builtin_clz(x);}
struct Group {int e,n=0,j[3];};
struct Test {
    U im[16], tab[4][16];
    int n,j[3];
    void make(U *p,int k){
        for(int i=0;i<16;++i){
            im[i]=i<k?(1U<<i):0;
            if(p[i]){
                U x=p[i]^(1U<<i); im[i]=0;
                while(x){im[i]^=im[__builtin_ctz(x)];x&=x-1;}
            }
        }
        for(int a=0;a<4;++a){
            tab[a][0]=0;
            for(int w=1;w<16;++w)
                tab[a][w]=tab[a][w&(w-1)]^im[4*a+__builtin_ctz(w)];
        }
    }
    U image(U x)const{return tab[0][x&15]^tab[1][x>>4&15]^tab[2][x>>8&15]^tab[3][x>>12];}
    bool good(const array<U,3>& v)const{
        U a=image(v[j[0]]); if(!a)return false;
        if(n==1)return true;
        U b=image(v[j[1]]); if(!b||a==b)return false;
        if(n==2)return true;
        U c=image(v[j[2]]); return c&&c!=a&&c!=b&&c!=(a^b);
    }
};
struct Solver{
    RNG rng;
    int k,nv,ne,b,order[33],vars[33][16],layers[33][16],nodes,cap;
    U mask,pm;
    bool used[33];
    array<U,3> col[33],unit[16];
    vector<Group> inc[33];
    vector<int> blocks;
    Solver(L B,bool unrestricted,L seed):rng{(B*0x9e3779b97f4a7c15ULL^seed)|1ULL}{
        k=__builtin_popcountll(B);mask=(1U<<k)-1;
        nv=ne=unrestricted?33:11;
        for(int e=0;e<ne;++e){
            int n=0;
            for(int t=0;t<33;++t)if((B>>t)&1){
                int a=(t+(unrestricted?e:12*e))%33;
                vars[e][n]=unrestricted?a:a%11;
                layers[e][n++]=unrestricted?0:a%3;
            }
            for(int v=0;v<nv;++v){
                Group g;g.e=e;
                for(int i=0;i<k;++i)if(vars[e][i]==v)g.j[g.n++]=layers[e][i];
                if(g.n)inc[v].push_back(g);
            }
        }
        if(unrestricted){blocks.push_back(-1);return;}
        int occ[11]={},distinct=0,trip=0;
        for(int i=0;i<k;++i)++occ[vars[0][i]];
        for(int a:occ){distinct+=a>0;trip+=a==3;}
        for(int z=0;2*z<=k;++z)if(trip<=k-2*z && k-2*z<=distinct)blocks.push_back(z);
        stable_sort(blocks.begin(),blocks.end(),[&](int a,int c){
            if(distinct==k && (!a || !c))return a==0 && c!=0;
            return abs(3*a-k)<abs(3*c-k);
        });
    }
    U T(U x)const{U a=x&pm,d=(x>>1)&pm;return (x&~(3*pm))|d|((a^d)<<1);}
    array<U,3> orbit(U x)const{U y=T(x);return {x,y,T(y)};}
    bool dfs(int depth){
        if(depth==nv)return true;
        if(++nodes>cap)return false;
        int v=order[depth],nt=0;
        Test tests[33];
        U eq[16]={};
        for(auto g:inc[v]){
            U p[16]={};int d=0;
            for(int i=0;i<k;++i){
                int a=vars[g.e][i];if(!used[a])continue;
                U x=col[a][layers[g.e][i]];
                while(x){int h=top(x);if(!p[h]){p[h]=x;++d;break;}x^=p[h];}
                if(!x)abort();
            }
            if(d==0 && g.n==1)continue;
            Test &t=tests[nt];t.n=g.n;
            for(int i=0;i<g.n;++i)t.j[i]=g.j[i];
            t.make(p,k);
            if(g.n==1 && d==k-1){
                U row=1;
                for(int i=0;i<k;++i)if(t.image(unit[i][g.j[0]]))row|=2U<<i;
                while(row>=2){int h=top(row)-1;if(!eq[h]){eq[h]=row;break;}row^=eq[h];}
                if(row==1)return false;
            }else ++nt;
        }
        int f=0,freebit[16],dep[16],nd=0;
        for(int i=0;i<k;++i)if(!eq[i])freebit[f++]=i;else dep[nd++]=i;
        U lim=1U<<f,idx=rng.next()&(lim-1),step=rng.next()|1;
        int tries=min<int>(lim,depth+1==nv?256:72);
        int branch=depth+4<nv?1:(depth+2<nv?3:12),kids=0;
        used[v]=true;
        for(int n=0;n<tries;++n,idx=(idx+step)&(lim-1)){
            U x=0;
            if(!nd)x=idx;
            else{
                for(U z=idx;z;z&=z-1)x|=1U<<freebit[__builtin_ctz(z)];
                for(int q=0;q<nd;++q){int i=dep[q];if(__builtin_parity((x&(eq[i]>>1)))!=(eq[i]&1))x|=1U<<i;}
            }
            if(!x)continue;
            auto o=orbit(x);bool ok=true;
            for(int q=0;q<nt;++q)if(!tests[q].good(o)){ok=false;break;}
            if(!ok)continue;
            col[v]=o;
            if(dfs(depth+1))return true;
            if(nodes>=cap||++kids>=branch)break;
        }
        used[v]=false;return false;
    }
    bool run(int restarts,int budget,int offset){
        for(int r=0;r<restarts && !blocks.empty();++r){
            b=blocks[(offset+r)%blocks.size()];pm=0;
            for(int i=0;i<b;++i)pm|=1U<<(2*i);
            for(int i=0;i<k;++i)unit[i]=orbit(1U<<i);
            for(int i=0;i<nv;++i){order[i]=i;used[i]=false;}
            for(int i=nv-1;i>0;--i)swap(order[i],order[rng.pick(i+1)]);
            nodes=0;cap=budget;
            if(dfs(0))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    int seconds=atoi(argv[1]);
    vector<L> todo;L B;
    while(cin>>B)todo.push_back(B);
    auto start=chrono::steady_clock::now();
    for(int pass=0;pass<6&&!todo.empty();++pass){
        vector<L>left;int attempted=0;
        for(L B:todo){
            if(chrono::steady_clock::now()-start>chrono::seconds(seconds)){left.push_back(B);continue;}
            ++attempted;
            bool found=false;
            for(int mode=0;mode<2&&!found;++mode){
                Solver s(B,mode,330031ULL+pass*456791ULL+mode*7127ULL);
                int nr=pass==0?(mode?4:3):(8<<(min(pass-1,3)));
                if(!s.run(nr,pass==0?64:150,pass*3))continue;
                cout<<B<<' '<<s.b;
                for(int t=0;t<33;++t)cout<<' '<<s.col[mode?t:t%11][mode?0:t%3];
                cout<<'\n';found=true;
            }
            if(!found)left.push_back(B);
        }
        cerr<<"pass "<<pass<<" attempted "<<attempted<<" remaining "<<left.size()<<"\n";
        todo.swap(left);if(!attempted)break;
    }
}
"""
(work/"solver.cpp").write_text(src)
exe = work/"solver"
subprocess.run(["c++","-std=c++17","-O3","-march=native",str(work/"solver.cpp"),"-o",str(exe)],check=True)
archive = work/"verified-candidates.txt"
with archive.open("w") as out:
    p = subprocess.run([str(exe),str(max(1,int(266-(time.monotonic()-start))))],
                       input="\n".join(map(str,sorted(surv))),text=True,stdout=out,
                       stderr=subprocess.PIPE,check=True)
print(p.stderr.strip(), flush=True)
done = set()
types = Counter()
sample = None
full = (1<<33)-1
for line in archive.read_text().splitlines():
    B,b,*cols = map(int,line.split())
    k = B.bit_count()
    assert B in surv and B not in done and len(cols)==33 and all(0<x<1<<k for x in cols)
    pts = [i for i in range(33) if (B>>i)&1]
    trans = {((B<<t)|(B>>(33-t)))&full for t in range(33)}
    assert surv[B] == sum(1<<(B&c).bit_count() for c in trans if c!=B)
    for t in range(33):
        piv = [0]*(k+1)
        for i in pts:
            x = cols[(i+t)%33]
            while x and piv[x.bit_length()]:
                x ^= piv[x.bit_length()]
            assert x, (B,t)
            piv[x.bit_length()] = x
    done.add(B)
    types[k,"free" if b<0 else "T"] += 1
    if k==16 and sample is None:
        sample = B,b,surv[B],cols
left = sorted(set(surv)-done)
print("k : verified T, unrestricted, unresolved")
for k in range(1,17):
    print(k,types[k,"T"],types[k,"free"],sum(B.bit_count()==k for B in left))
print("Verified:",len(done),"of",len(surv),"rank checks:",33*len(done))
print("Archive SHA256:",hashlib.sha256(archive.read_bytes()).hexdigest())
print("Example (mask,b,2^k H,columns):",sample)
if len(left)<=300:
    print("Unresolved masks:",left)
else:
    raw = np.array(left,dtype="<u8").tobytes()
    print("Unresolved masks, base85(zlib(little-endian uint64 array)):",
          base64.b85encode(zlib.compress(raw,9)).decode())
print("Elapsed seconds:",round(time.monotonic()-start,2))
```
