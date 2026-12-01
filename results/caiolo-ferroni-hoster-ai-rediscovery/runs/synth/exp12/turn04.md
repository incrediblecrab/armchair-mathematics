```python
from itertools import permutations, product
from functools import cache
from collections import Counter
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess, ctypes.util

@cache
def parts(n):
    if not n: return [()]
    return [s+(k,) for s in parts(n-1) for k in range(max(s,default=-1)+2)]
@cache
def canon(n,A,B,E):
    return min((n,sum(1<<p[i] for i in range(n) if A>>i&1),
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
using Z=mpz_class;
using V=vector<Z>;
using K=array<int,3>;
static int ix[72][72][72];
static Z weights[3][5][72][72],bias[77];
static vector<K> coords;
static const int D=12;
void finish(Z& T,int r){
    if(!r){T=1;return;}
    static_assert(GMP_NUMB_BITS==64);
    mp_limb_t inp[D*76]={}, out[D*75], acc[D]={}, diff[D];
    T+=bias[r+1];
    assert(T>0 && mpz_size(T.get_mpz_t())<=size_t((r+1)*D));
    size_t cnt;
    mpz_export(inp,&cnt,-1,sizeof(mp_limb_t),0,0,T.get_mpz_t());
    for(int i=0;i<=(r-1)/2;i++){
        auto lo=inp+i*D,hi=inp+(r-i)*D;
        if(r&1) swap(lo,hi);
        mpn_sub_n(diff,hi,lo,D);
        mpn_add_n(acc,acc,diff,D);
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
    cin>>T;vector<K> targets(T);
    memset(ix,-1,sizeof(ix));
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
            for(auto& k:targets)
                cout<<h[ix[k[0]][k[1]][k[2]]].get_str(16)<<'\n';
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
    rusage ru;getrusage(RUSAGE_SELF,&ru);
    cerr<<"states/core="<<L<<" peak_MiB="<<ru.ru_maxrss/1024<<'\n';
}
'''
def batches(targets,cap):
    def volume(ts):
        A=max(s[0] for s in ts); B=max(s[1] for s in ts)
        h=[[0]*(B+2) for _ in range(A+2)]
        for a,b,c in ts: h[a][b]=max(h[a][b],1+c)
        tot=0
        for a in range(A,-1,-1):
            for b in range(B,-1,-1):
                h[a][b]=max(h[a][b],h[a+1][b],h[a][b+1]);tot+=h[a][b]
        return tot
    if volume(targets)<=cap or len(targets)==1: return [targets]
    best=None
    for axis in range(3):
        for v in sorted({s[axis] for s in targets})[:-1]:
            left=[s for s in targets if s[axis]<=v];right=[s for s in targets if s[axis]>v]
            l,r=volume(left),volume(right)
            key=l+r+max(l,r)*0.45
            if best is None or key<best[0]: best=key,left,right
    return batches(best[1],cap)+batches(best[2],cap)

# A dyadic mesh: index 0 is 1, index 16*t+j is (32-j)/2^(5+t).
def rootcheck(h,old):
    g=[]
    for v in h[:-1]: g.append(v-(g[-1] if g else 0))
    assert len(g)==73 and g==g[::-1] and g[-1]==h[-1]
    end=16*110
    def sign(i):
        if i==end: return 1
        t,j=divmod(i,16)
        p,k=32-j,5+t
        s=g[-1]
        for j,v in enumerate(reversed(g[:-1]),1): s=-p*s+(v<<(k*j))
        return (s>0)-(s<0)
    def test(points):
        signs=[sign(i) for i in points]
        assert signs[0] and signs[-1]
        ch=[]; last=points[0];prev=signs[0]
        for i,s in zip(points[1:],signs[1:]):
            if s:
                if prev!=s: ch.append((last,i))
                last,prev=i,s
        return ch
    cuts=[0,32,16*60,end]
    if old:
        ch=test(sorted(set(old+cuts)))
        if len(ch)==36:
            return old,tuple(sum(b<=v for a,b in ch) for v in cuts[1:-1])
    ch=test(list(range(end+1)))
    if len(ch)!=36: return None,len(ch)
    old=[0]+[(j+i)//2 for (_,j),(i,_) in zip(ch,ch[1:])]+[end]
    return old,tuple(sum(b<=v for a,b in ch) for v in cuts[1:-1])

with TemporaryDirectory(prefix="f12calc_") as tmp:
    path=Path(tmp);(path/'solve.cpp').write_text(cpp)
    cmd=['c++','-O3','-std=c++17',str(path/'solve.cpp'),'-o',str(path/'solve'),
         '-l:'+ctypes.util.find_library('gmp')]
    res=subprocess.run(cmd,capture_output=True,text=True)
    if res.returncode: raise RuntimeError(res.stderr[:4000])
    targets=[(a,b,71-a-b) for a in range(1,36) for b in range(a,72-a)]
    cap=24000
    lim=Path('/sys/fs/cgroup/memory.max')
    if lim.is_file():
        val=lim.read_text().strip()
        if val.isdigit(): cap=min(cap,max(15000,int(val)//42000))
    groups=batches(targets,cap)
    print("batches",len(groups),"sizes",[len(g) for g in groups],"cap",cap,flush=True)
    hist=Counter();bad=[];old=None;t0=monotonic()
    for group in groups:
        ts=[(0,0,0)]+sorted(group,key=lambda s:(s[0],s[2]))
        inp=prefix+str(len(ts))+'\n'+'\n'.join(' '.join(map(str,s)) for s in ts)
        res=subprocess.run([str(path/'solve')],input=inp,text=True,capture_output=True)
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
        hist.update(stat)
        print("batch bounds",[(min(s[i] for s in group),max(s[i] for s in group)) for i in range(3)],
              "N",len(group),res.stderr.strip(),"root histogram (-1,-1/4),(-1,-2^-60)",dict(stat),
              "elapsed",round(monotonic()-t0,1),flush=True)
    print("TOTAL",sum(hist.values()),dict(hist),"unresolved",bad,flush=True)
```
