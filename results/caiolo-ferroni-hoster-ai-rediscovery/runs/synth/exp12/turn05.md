```python
from itertools import permutations, product
from functools import cache
from collections import Counter
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from ctypes.util import find_library
import subprocess

@cache
def parts(n):
    if not n: return [()]
    return [s+(k,) for s in parts(n-1) for k in range(max(s,default=-1)+2)]
@cache
def canon(n,A,B,E):
    return min((n, sum(1<<p[i] for i in range(n) if A>>i&1),
                sum(1<<p[i] for i in range(n) if B>>i&1),
                tuple(sorted(tuple(sorted((p[i],p[j]))) for i,j in E)))
               for p in permutations(range(n)))
start=canon(4,3,12,((0,2),(0,3),(1,2),(1,3)))
def subs(m): return [s for s in range(m+1) if s&m==s]
@cache
def kernel(core):
    n,A,B,E=core
    out=Counter()
    for f in parts(n):
        m=max(f)+1
        g=[sum(1<<i for i in range(n) if f[i]==k) for k in range(m)]
        N=(A,B,(1<<n)-1)
        M=tuple(sum(1<<k for k in range(m) if g[k]&v) for v in N)
        for flags in product(*(subs(v) for v in M)):
            adj=[1<<i for i in range(n)]
            for i,j in E: adj[i]|=1<<j; adj[j]|=1<<i
            for s,v in zip(flags,N):
                for i in range(n):
                    if v>>i&1 and s>>f[i]&1: adj[i]|=v&g[f[i]]
            for group in g:
                h=group&-group
                while True:
                    z=h
                    for i in range(n):
                        if h>>i&1: z|=adj[i]&group
                    if h==z: break
                    h=z
                if h!=group: break
            else:
                Q={tuple(sorted((f[i],f[j]))) for i,j in E if f[i]!=f[j]}
                for s,v in zip(flags,M):
                    Q.update(tuple(sorted((i,j))) for i in range(m) if s>>i&1
                             for j in range(m) if i!=j and v>>j&1)
                q=canon(m,*M[:2],tuple(sorted(Q)))
                p,b,c=[s.bit_count() for s in flags]
                for u,v,w in product(range(p+1),range(b+1),range(c+1)):
                    out[q,w,v,u]+=(-1)**(p+b+c-u-v-w)*comb(p,u)*comb(b,v)*comb(c,w)
    return {k:x for k,x in out.items() if x}
cores={start};todo=[start]
while todo:
    for q,*_ in kernel(todo.pop()):
        if q not in cores: cores.add(q);todo.append(q)
cores=sorted(cores,key=lambda q:(q[0],-len(q[-1]),q))
assert cores[-1]==start
edges=[(cores.index(q),i,w,v,u,m) for i,p in enumerate(cores)
       for (q,w,v,u),m in kernel(p).items()]
prefix=' '.join(map(str,[len(cores),*(q[0] for q in cores),len(edges),
                         *(v for edge in edges for v in edge)]))+'\n'
# For every proper flat, extend each upper maximal chain down to a maximal
# chain. The marked flat has at most 75 possible ranks. Thm 4.9 bounds
# H_upper(1) by 2^73 times its maximal-chain count. Complete-graph bound:
assert 75*2**73*factorial(75)*factorial(74)//2**74 < 2**767
cpp=r'''
#include <gmpxx.h>
#include <array>
#include <vector>
#include <map>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <cstring>
#include <sys/resource.h>
using namespace std;
using Z=mpz_class;using V=vector<Z>;using K=array<int,3>;
static int ix[72][72][72];
static Z weights[3][5][72][72],bias[77];
static vector<K> coords;
static const int D=12;
void finish(Z& T,int r){
    if(!r){T=1;return;}
    static_assert(GMP_NUMB_BITS==64);
    mp_limb_t inp[D*76]={},out[D*75],acc[D]={},diff[D];
    T+=bias[r+1];
    assert(T>0 && mpz_size(T.get_mpz_t())<=size_t((r+1)*D));
    size_t cnt;
    mpz_export(inp,&cnt,-1,sizeof(mp_limb_t),0,0,T.get_mpz_t());
    for(int i=0;i<=(r-1)/2;i++){
        auto lo=inp+i*D,hi=inp+(r-i)*D;
        if(r&1) swap(lo,hi);
        mpn_sub_n(diff,hi,lo,D);mpn_add_n(acc,acc,diff,D);
        memcpy(out+i*D,acc,D*sizeof(mp_limb_t));
        memcpy(out+(r-1-i)*D,acc,D*sizeof(mp_limb_t));
    }
    mpz_import(T.get_mpz_t(),r*D,-1,sizeof(mp_limb_t),0,0,out);
    if(r&1) T=-T;
}
inline void dot(Z& z,const V& h,int axis,int w,const K& s){
    if(axis!=2 && !w) return;
    K j=s;
    for(int k=0;k<s[axis];k++){
        const Z& t=weights[axis][w][s[axis]][k];
        int sz=mpz_size(t.get_mpz_t()); if(!sz) continue;
        j[axis]=k;
        const Z& v=h[ix[j[0]][j[1]][j[2]]];
        if(sz==1) mpz_addmul_ui(z.get_mpz_t(),v.get_mpz_t(),t.get_ui());
        else mpz_addmul(z.get_mpz_t(),v.get_mpz_t(),t.get_mpz_t());
    }
}
const V& transform(V& buf,const V& h,int axis,int w){
    if(axis!=2 && !w) return h;
    buf=h;
    for(size_t i=0;i<h.size();i++) dot(buf[i],h,axis,w,coords[i]);
    return buf;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int ax=0;ax<3;ax++)for(int w=0;w<=4;w++){
        auto &t=weights[ax][w];t[0][0]=1;
        for(int n=1;n<72;n++)for(int j=0;j<=n;j++){
            t[n][j]=t[n-1][j]*(w+(ax==2?j:0));
            if(j) t[n][j]+=t[n-1][j-1];
        }
    }
    Z half=Z(1)<<(64*D-1);
    for(int k=1;k<77;k++) bias[k]=(bias[k-1]<<(64*D))+half;
    int N,M,T;cin>>N;vector<int> n(N);for(auto& x:n)cin>>x;
    vector<map<K,vector<pair<int,int>>>> ed(N);vector<K> self(N);
    cin>>M;for(int i=0;i<M;i++){
        int q,p,m;K k;cin>>q>>p>>k[0]>>k[1]>>k[2]>>m;
        assert(q<=p);ed[q][k].push_back({p,m});
        if(q==p){assert(m==1);self[q]=k;}
    }
    cin>>T;vector<K> targets(T);memset(ix,-1,sizeof(ix));
    for(auto& k:targets){cin>>k[0]>>k[1]>>k[2];ix[k[0]][k[1]][k[2]]=-2;}
    for(int a=71;a>=0;a--)for(int b=71;b>=0;b--)for(int c=71;c>=0;c--)
        if(ix[a][b][c]==-2){
            if(a)ix[a-1][b][c]=-2;
            if(b)ix[a][b-1][c]=-2;
            if(c)ix[a][b][c-1]=-2;
        }
    for(int a=0;a<72;a++)for(int b=0;b<72;b++)for(int c=0;c<72;c++)
        if(ix[a][b][c]==-2){ix[a][b][c]=coords.size();coords.push_back({a,b,c});}
    size_t L=coords.size();vector<V> inc(N);
    for(int q=0;q<N;q++){
        V h=move(inc[q]);h.resize(L);
        auto [sw,sv,su]=self[q];
        {
            V hc(L),hcb(L);
            for(size_t i=0;i<L;i++){
                auto& s=coords[i];
                dot(hc[i],h,2,sw,s);
                hcb[i]=hc[i];dot(hcb[i],hc,1,sv,s);
                h[i]+=hcb[i];dot(h[i],hcb,0,su,s);
                finish(h[i],n[q]+s[0]+s[1]+s[2]-1);
                hc[i]+=h[i];hcb[i]+=h[i];
            }
        }
        if(q==N-1){
            for(auto& k:targets)cout<<h[ix[k[0]][k[1]][k[2]]].get_str(16)<<'\n';
            break;
        }
        int W=-1,VV=-1;V b1,b2,b3;const V *h1=nullptr,*h2=nullptr;
        for(const auto& [key,ls]:ed[q]){
            if(ls.size()==1 && ls[0].first==q)continue;
            auto [w,v,u]=key;
            if(W!=w){h1=&transform(b1,h,2,w);W=w;VV=-1;}
            if(VV!=v){h2=&transform(b2,*h1,1,v);VV=v;}
            const V& h3=transform(b3,*h2,0,u);
            for(auto [p,m]:ls)if(q!=p){
                auto& row=inc[p];row.resize(L);
                for(size_t i=0;i<L;i++){
                    if(m==1)row[i]+=h3[i];
                    else if(m==-1)row[i]-=h3[i];
                    else if(m>0)mpz_addmul_ui(row[i].get_mpz_t(),h3[i].get_mpz_t(),m);
                    else mpz_submul_ui(row[i].get_mpz_t(),h3[i].get_mpz_t(),-m);
                }
            }
        }
    }
    rusage ru;getrusage(RUSAGE_SELF,&ru);cerr<<L<<" states/core; "<<ru.ru_maxrss/1024<<" MiB";
}
'''
def rootcheck(h,old):
    g=[]
    for v in h[:-1]: g.append(v-(g[-1] if g else 0))
    assert len(g)==73 and g==g[::-1] and g[-1]==h[-1] and g[0]>0
    end=16*110
    @cache
    def sign(i):
        if i==end: return 1  # x=0
        t,j=divmod(i,16)
        p,k=32-j,5+t
        s=g[-1]
        for j,v in enumerate(reversed(g[:-1]),1): s=-p*s+(v<<(k*j))
        return (s>0)-(s<0)
    cuts=[0,32,16*60,end]
    assert all(sign(i) for i in cuts)
    def test(points):
        ch=[]; last=0;prev=sign(0)
        for i in points:
            s=sign(i)
            if s:
                if prev!=s: ch.append((last,i))
                last,prev=i,s
        return ch
    ch=test(sorted(set(old+cuts))) if old else []
    if len(ch)!=36:
        ch=test(range(end+1))
        if len(ch)!=36: return None,len(ch)
        old=[0]+[(j+i)//2 for (_,j),(i,_) in zip(ch,ch[1:])]+[end]
    return old,tuple(sum(b<=v for a,b in ch) for v in cuts[1:-1])

# A complete c-slab shares all its projections. Minimize the total number
# of states over contiguous c-slabs, rather than repeatedly peeling corners.
A=[sum(72-c-a for a in range((71-c)//2+1))-1 for c in range(70)]
def volume(lo,hi): return (lo+1)*A[lo]+sum(A[lo+1:hi+1])
cap=31000
lim=Path('/sys/fs/cgroup/memory.max')
if lim.is_file():
    v=lim.read_text().strip()
    if v.isdigit(): cap=min(cap,max(15000,int(v)//75000))
@cache
def plan(lo):
    if lo==70: return 0,[]
    poss=[]
    for hi in range(lo,70):
        vol=volume(lo,hi)
        if vol>cap and hi>lo: break
        t,tail=plan(hi+1);poss.append((vol+t,[(lo,hi)]+tail))
    return min(poss)
cost,slabs=plan(0)
print("cap",cap,"planned states/core",cost,"c slabs",slabs,flush=True)
with TemporaryDirectory(prefix="f12calc_") as tmp:
    path=Path(tmp);(path/'solve.cpp').write_text(cpp)
    cmd=['c++','-O3','-std=c++17',str(path/'solve.cpp'),'-o',str(path/'solve'),'-l:'+find_library('gmp')]
    res=subprocess.run(cmd,capture_output=True,text=True)
    if res.returncode: raise RuntimeError(res.stderr[:4000])
    import hashlib
    hist=Counter();bad=[];old=None;t0=monotonic();digest=hashlib.sha256()
    byc={}
    def run(group):
        global old
        ts=[(0,0,0)]+group
        inp=prefix+str(len(ts))+'\n'+'\n'.join(' '.join(map(str,s)) for s in ts)
        res=subprocess.run([str(path/'solve')],input=inp,text=True,capture_output=True)
        if res.returncode==-9 and len(group)>1:
            print("reducing batch",group[0],group[-1],flush=True)
            t=sorted(group)
            run(t[:len(t)//2]);run(t[len(t)//2:]);return
        if res.returncode: raise RuntimeError((res.returncode,res.stderr,group[0],group[-1]))
        data=res.stdout.splitlines();assert len(data)==len(ts)
        stat=Counter()
        for (a,b,c),s in zip(ts,data):
            r=3+a+b+c
            num=int(s,16)*(-1)**r
            buf=num.to_bytes(r*96,'little')
            h=[int.from_bytes(buf[i:i+96],'little') for i in range(0,len(buf),96)]
            if (a,b,c)==(0,0,0):
                assert h==[3,11,3];continue
            assert h==h[::-1] and min(h)>0
            assert h[0]==factorial(c+1)-factorial(c+2)*(2**a+2**b)+factorial(c+3)*2**(a+b)
            old,counts=rootcheck(h,old)
            if old is None:
                bad.append((a,b,c));print("UNRESOLVED",a,b,c,counts,h,flush=True)
            stat[counts]+=1
            byc.setdefault(c,[]).append((a,counts))
            digest.update(bytes((a,b,c))+buf)
        hist.update(stat)
        print("c",min(s[2] for s in group),max(s[2] for s in group),"N",len(group),res.stderr,
              "root counts (-1,-1/4),(-1,-2^-60)",dict(stat),"elapsed",round(monotonic()-t0,1),flush=True)
    for lo,hi in slabs:
        run([(a,71-c-a,c) for c in range(lo,hi+1) for a in range(1,(71-c)//2+1)])
    print("TOTAL",sum(hist.values()),dict(hist),"unresolved",bad,"digest",digest.hexdigest(),flush=True)
    print("by c, number with all 36 above -1 and below -2^-60:",
          [sum(k==(10,36) for _,k in byc[c]) for c in range(70)],flush=True)
```
