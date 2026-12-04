```python
from functools import cache
from itertools import product, accumulate, combinations
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time

@cache
def parts(n,r,h):
    if not n: return ((),)
    if not r: return ()
    return tuple((i,)+p for i in range((n+r-1)//r,min(h,n)+1)
                 for p in parts(n-i,r-1,i))
@cache
def pref(a): return tuple(accumulate(a))
def dom(a,m):
    return len(a)<=len(m) and all(x>=y for x,y in zip(pref(a),pref(m)))
@cache
def col(a): return tuple(sum(i>j for i in a) for j in range(max(a,default=0)))
@cache
def down(a,s,r):
    return tuple(p for z in product(*(range(max(lo,hi-s),hi+1)
                 for hi,lo in zip(a,a[1:]+(0,)))) if sum(a)-sum(z)==s
                 for p in [tuple(filter(None,z))] if len(p)<=r)
@cache
def up(b,s):
    return tuple(tuple(filter(None,(x+y for x,y in zip(b+(0,),(f,)+ds))))
                 for ds in product(*(range(min(s,hi-lo)+1)
                 for hi,lo in zip(b,b[1:]+(0,)))) for f in [s-sum(ds)] if f>=0)
@cache
def hook(a,k):
    return Counter(k*(x-j-1)+col(a)[j]-i for i,x in enumerate(a) for j in range(x))
def key(z): return tuple(sorted((e,c) for e,c in z.items() if c))
@cache
def mac(a,b,k):
    z=hook(a,k).copy()
    z.subtract(hook(b,k)); z[1]-=sum(a)-sum(b)
    for i,bi in enumerate(b):
        if a[i]==bi: continue
        for j in range(bi):
            if col(a)[j]!=col(b)[j]: continue
            l=col(b)[j]-i-1; x=bi-j-1; y=a[i]-j-1
            z[k*x+l+1]+=1; z[k*(y+1)+l]+=1
            z[k*(x+1)+l]-=1; z[k*y+l+1]-=1
    return key(z)
@cache
def hl(v,b):
    return key(Counter(b.count(j) for j in set(b) if b.count(j)>v.count(j)))

def vertical_control():
    t,q=2,8
    @cache
    def add(b,h):
        z=b+(0,)*(5-len(b))
        out=[]
        for I in combinations(range(5),h):
            a=tuple(z[i]+(i in I) for i in range(5))
            if all(x>=y for x,y in zip(a,a[1:])): out.append(tuple(filter(None,a)))
        return out
    @cache
    def cell(a,i,j,q):
        arm=a[i]-1-j; leg=col(a)[j]-i-1
        return Fraction(1-q**arm*t**(leg+1),1-q**(arm+1)*t**leg)
    @cache
    def pieri(a,b,q):
        return prod(cell(a,i,j,q)/cell(b,i,j,q) for i,bi in enumerate(b)
                    if a[i]==bi for j in range(bi) if col(a)[j]!=col(b)[j])
    U={():{():1}}
    for n in range(1,17):
        for a in parts(n,5,n):
            h=len(a); b=tuple(x-1 for x in a if x>1); row=Counter()
            for u,c in U[b].items():
                for v in add(u,h): row[v]+=c*pieri(v,u,0)
            for v in add(b,h):
                if v!=a:
                    c=pieri(v,b,q)
                    for m,y in U[v].items(): row[m]-=c*y
            U[a]={m:y for m,y in row.items() if y}
    return {(a,m):y*prod((2**e-1)**c for e,c in hook(a,3).items())
            for a,row in U.items() if len(a)==4 and sum(a)==16
            for m,y in row.items() if len(m)==5}

cpp=r'''
#include <bits/stdc++.h>
#include <immintrin.h>
#include <gmpxx.h>
using namespace std;
using L=unsigned long long;
constexpr int K=4,BITS=64*K;
struct W {L x[K]{};};
inline void plusw(W &a,const W &b){
    unsigned char c=0;
    for(int j=0;j<K;j++) c=_addcarry_u64(c,a.x[j],b.x[j],a.x+j);
}
inline void minusw(W &a,const W &b){
    unsigned char c=0;
    for(int j=0;j<K;j++) c=_subborrow_u64(c,a.x[j],b.x[j],a.x+j);
}
inline bool zero(const W &a){L u=0;for(auto v:a.x)u|=v;return !u;}
inline bool neg(const W &a){return a.x[K-1]>>63;}
inline bool one(const W &a){return a.x[0]==1 && !a.x[1] && !a.x[2] && !a.x[3];}
mpz_class decimal(const W &a){
    mpz_class z; mpz_import(z.get_mpz_t(),K,-1,sizeof(L),0,0,a.x);
    if(neg(a))z-=mpz_class(1)<<BITS;
    return z;
}
int ceilog(int n){return n<=1?0:32-__builtin_clz(unsigned(n-1));}
struct P {int lo=0,height=0;vector<W> v;};
void times1(P &a,int e){
    int n=a.v.size(); a.v.resize(n+e);
    for(int j=n-1;j>=0;--j)minusw(a.v[j+e],a.v[j]);
}
void div1(P &a,int e){
    int n=a.v.size();
    if(n<e)throw runtime_error("bad quotient size");
    for(int j=e;j<n;++j)plusw(a.v[j],a.v[j-e]);
    for(int j=n-e;j<n;++j)if(!zero(a.v[j]))throw runtime_error("nonzero division remainder");
    a.v.resize(n-e);
}
void combine(P &s,const P &z,bool sub){
    if(s.v.empty()&&!sub){s=z;return;}
    if(z.lo<s.lo){s.v.insert(s.v.begin(),s.lo-z.lo,W{});s.lo=z.lo;}
    int d=z.lo-s.lo,n=z.v.size();
    if((int)s.v.size()<d+n)s.v.resize(d+n);
    if(sub){for(int i=0;i<n;++i)minusw(s.v[d+i],z.v[i]);}
    else {for(int i=0;i<n;++i)plusw(s.v[d+i],z.v[i]);}
}
void finish(P &a){
    auto &v=a.v;
    while(!v.empty() && zero(v.back()))v.pop_back();
    int d=0;while(d<(int)v.size()&&zero(v[d]))++d;
    if(d){v.erase(v.begin(),v.begin()+d);a.lo+=d;}
    L mask[K]{};bool negative=false;
    for(const W &w:v){
        L f=-L(neg(w));negative|=bool(f);
        for(int j=0;j<K;++j)mask[j]|=w.x[j]^f;
    }
    int bits=0;for(int j=0;j<K;++j)if(mask[j])bits=64*j+64-__builtin_clzll(mask[j]);
    a.height=bits+negative;
}
struct Node {int tag,D,diag;vector<pair<int,int>> A,H;};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int nf,nn,control;cin>>nf>>nn>>control;
    vector<vector<pair<int,int>>> f(nf);
    for(auto &z:f){int l;cin>>l;while(l--){int e,c;cin>>e>>c;z.emplace_back(e,c);}}
    vector<Node> nodes(nn);vector<int> uses(nn);vector<P> val(nn);
    for(auto &u:nodes){
        int l,h;cin>>u.tag>>u.D>>u.diag>>l>>h;
        u.A.resize(l);u.H.resize(h);
        for(auto *v:{&u.A,&u.H})for(auto &[i,w]:*v){cin>>i>>w;++uses[i];}
    }
    long long pairs=0,pos=0,negative=0,gaps=0,leadbad=0,lowmulti=0,zeropolys=0;
    int maxcert=0;map<vector<int>,int> unused;
    for(int id=0;id<nn;id++){
        auto &u=nodes[id];P s;int bound=0,den=0,terms=1;
        if(u.diag>=0){
            s.v.resize(1);s.v[0].x[0]=1;bound=1;
            for(auto [e,c]:f[u.diag])for(int j=0;j<c;j++){
                if(e>1){times1(s,e);div1(s,1);bound+=ceilog(e);}
            }
        }else{
            // Factor the componentwise minimum weight out of the first sum.
            int low[320]{},z[320]{};int mx=0;
            for(auto [p,w]:u.A)for(auto [e,c]:f[w])mx=max(mx,e);
            if(mx>=320)throw runtime_error("factor exponent too large");
            bool first=true;
            for(auto [p,w]:u.A){
                for(auto [e,c]:f[w])z[e]=c;
                for(int e=1;e<=mx;e++)low[e]=first?z[e]:min(low[e],z[e]);
                for(auto [e,c]:f[w])z[e]=0;
                first=false;
            }
            int common=0;
            for(int e=1;e<=mx;e++){den+=max(0,-low[e]);common+=max(0,low[e]);}
            for(auto [p,w]:u.A){
                P a=val[p];int cnt=common;
                for(auto [e,c]:f[w])z[e]=c;
                for(int e=1;e<=mx;e++)for(int j=low[e];j<z[e];j++){times1(a,e);cnt++;}
                for(auto [e,c]:f[w])z[e]=0;
                bound=max(bound,val[p].height+cnt);combine(s,a,false);
            }
            for(int e=1;e<=mx;e++)for(int i=0;i<low[e];i++)times1(s,e);
            for(int e=mx;e>=1;e--)for(int i=low[e];i<0;i++)div1(s,e);
            for(auto [p,w]:u.H){
                P a=val[p];int cnt=den;
                for(auto [e,c]:f[w])for(int j=0;j<c;j++){times1(a,e);cnt++;}
                bound=max(bound,val[p].height+cnt);combine(s,a,true);
            }
            terms+=u.A.size()+u.H.size();
        }
        finish(s);
        if(u.diag<0)bound=max(bound,s.height+den)+ceilog(terms);
        // Every coefficient of the cleared identity is strictly smaller
        // than 2^bound in absolute value and vanishes modulo 2^BITS.
        if(bound>BITS)throw runtime_error("insufficient certificate bits: "+to_string(bound));
        maxcert=max(maxcert,bound);
        if(u.tag>=0){
            pairs++;zeropolys+=s.v.empty();
            leadbad+=s.v.empty()||s.lo+(int)s.v.size()-1!=u.D||!one(s.v.back());
            if(!s.v.empty())lowmulti+=!neg(s.v.front())&&!one(s.v.front());
            for(int i=0;i<(int)s.v.size();i++){
                auto &w=s.v[i];if(zero(w))gaps++;else if(neg(w)){
                    if(negative<8)cout<<"NEG "<<u.tag<<" "<<s.lo+i<<" "<<decimal(w)<<"\n";
                    negative++;
                }else pos++;
            }
            if(control){
                mpz_class v=0;
                for(auto i=s.v.rbegin();i!=s.v.rend();i++){v*=2;v+=decimal(*i);}
                v<<=s.lo;cout<<"CTL "<<u.tag<<" "<<v<<"\n";
            }
            if(u.tag==0&&!s.v.empty()){
                int mid=s.v.size()/2;
                cout<<"SAMPLE "<<s.lo<<" "<<s.lo+s.v.size()-1<<" "<<s.lo+mid<<" "
                    <<decimal(s.v[mid])<<"\n";
            }
        }
        for(auto *v:{&u.A,&u.H})for(auto [i,w]:*v)if(!--uses[i])val[i]=P{};
        if(uses[id])val[id]=move(s);
    }
    cout<<"TOTAL pairs positive negative interior_zeros wrong_top bottom_gt1 zero_polys certificate_bits "
        <<pairs<<" "<<pos<<" "<<negative<<" "<<gaps<<" "<<leadbad<<" "<<lowmulti<<" "
        <<zeropolys<<" "<<maxcert<<"\n";
}
'''

def run(n,k,exe,wd,control=None,span=None):
    start=time.monotonic()
    aa=[a for a in parts(n,4,n) if len(a)==4]
    if span: aa=aa[slice(*span)]
    mm=[m for m in parts(n,5,n) if len(m)==5]
    targets=[(a,m) for a in aa for m in mm if dom(a,m)]
    sample={16:((7,4,3,2),(4,4,3,3,2)),24:((11,6,4,3),(6,5,5,4,4)),
            27:((13,7,5,2),(8,6,5,4,4))}[n]
    if sample in targets:
        targets.remove(sample);targets.insert(0,sample)
    tag={p:i for i,p in enumerate(targets)}
    F={};rows=[];ids={}
    def fid(f):
        if f not in F: F[f]=len(F)
        return F[f]
    def visit(a,m):
        pair=a,m
        if pair in ids: return ids[pair]
        diag=-1;A=[];H=[]
        if a==m: diag=fid(key(hook(a,k)))
        else:
            b,s=m[:-1],m[-1]
            A=[(visit(p,b),fid(mac(a,p,k))) for p in down(a,s,len(b)) if dom(p,b)]
            H=[(visit(a,v),fid(hl(v,b))) for v in up(b,s) if v!=m and dom(a,v)]
            assert A
        D=k*sum(x*(x-1)//2 for x in a)+sum(i*x for i,x in enumerate(m))
        ids[pair]=len(rows)
        rows.append((tag.get(pair,-1),D,diag,A,H))
        return ids[pair]
    for p in targets: visit(*p)
    path=wd/"plan"
    with path.open("w") as out:
        print(len(F),len(rows),int(control is not None),file=out)
        for f in F: print(len(f),*(v for s in f for v in s),file=out)
        for tagi,D,diag,A,H in rows:
            print(tagi,D,diag,len(A),len(H),*(v for s in A+H for v in s),file=out)
    print("grid",n,k,span,"plan nodes",len(rows),"sample",targets[0],
          "built in",round(time.monotonic()-start,1),flush=True)
    with path.open() as inp:
        result=subprocess.run([exe],stdin=inp,capture_output=True,text=True)
    checked=0
    for line in result.stdout.splitlines():
        if line.startswith("CTL "):
            _,i,x=line.split();p=targets[int(i)]
            assert int(x)==control[p],p
            checked+=1
        elif line.startswith("NEG "):
            _,i,d,c=line.split();print("negative candidate",targets[int(i)],k,d,c,flush=True)
        else: print(line,flush=True)
    if result.returncode: raise RuntimeError(result.stderr[:2000])
    if control is not None:
        assert checked==len(targets)==len(control)
        print("Independent vertical-Pieri exact t=2 matches:",checked,flush=True)
    print("grid seconds",round(time.monotonic()-start,1),flush=True)

with TemporaryDirectory() as tmp:
    wd=Path(tmp);src=wd/"scan.cpp";exe=wd/"scan"
    src.write_text(cpp)
    subprocess.run(["c++","-std=c++17","-O3","-march=native",str(src),
                    "-lgmpxx","-lgmp","-o",str(exe)],check=True)
    run(16,3,exe,wd,vertical_control())
    run(24,5,exe,wd)
    run(27,5,exe,wd)
    run(27,9,exe,wd)
```
