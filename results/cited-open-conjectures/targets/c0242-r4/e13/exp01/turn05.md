```python
from math import gcd
from bisect import bisect_right
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
from sympy import primerange

n,H,m,Q=8194,4097,8192,4096
P=list(map(int,primerange(H+1,n+1)))
B=[1]
for k in range(H):
    B.append(B[-1]*(n-k)//(k+1))
R={}
z=1
for k in range(m+1):
    if k%4==0: R[k]=z%Q
    if k<m: z=z*(m-k)//(k+1)
U=[R.get(k-1,0) for k in range(H+1)]
V=[R.get(k,0)+R.get(k-2,0) for k in range(H+1)]
W=[R.get(k,0)-R.get(k-2,0) for k in range(H+1)]
G=[(Q,Q,Q)]*(H+1)
for k in range(4095,-1,-1):
    G[k]=tuple(gcd(a,b) for a,b in zip(G[k+1],(U[k],V[k],W[k])))

# A table contains EVERY ternary suffix assignment, including duplicate
# keys. A collision is immediately joined to the next prime. No sorting,
# storage cap, or uniqueness assumption can discard a collision.
src=r'''
#include <cstdio>
#include <vector>
#include <algorithm>
#include <cstdint>
using namespace std;
using u32=uint32_t;
struct Pair {int x,y;};
Pair add(Pair a,Pair b,int p){int x=a.x+b.x,y=a.y+b.y;return {x>=p?x-p:x,y>=p?y-p:y};}
Pair sub(Pair a,Pair b,int p){int x=a.x-b.x,y=a.y-b.y;return {x<0?x+p:x,y<0?y+p:y};}
struct Chunk{int a,w,size;};
struct Entry{u32 key,id;};
struct Stage{
    int p,end,start,first,split,last,shift=0;
    vector<vector<Pair>> t;
    vector<Entry> rows;
    vector<u32> offsets;
    unsigned long long hits=0,passed=0;
    int g[3]; bool dy=false;
};
vector<Stage>S; vector<Chunk>C; vector<int> digit,allowFirst;
vector<int> U,V,W; int D;
int pw(int n){int z=1;while(n--)z*=3;return z;}
void chunks(int a,int b){
    while(a<b){int w=min(6,b-a);C.push_back({a,w,pw(w)});a+=w;}
}
template<class F> void enumerate(const Stage&s,int low,int i,Pair r,u32 id,F& f,bool neg){
    if(i<low){f(r,id);return;}
    const auto &v=s.t[i];
    for(u32 j=0;j<v.size();++j)
        enumerate(s,low,i-1,neg?sub(r,v[j],s.p):add(r,v[j],s.p),id*C[i].size+j,f,neg);
}
void setdigits(int lo,int hi,u32 id){
    for(int j=lo;j<hi;++j){digit[j]=id%C[j].size;id/=C[j].size;}
}
void table(Stage&s){
    int w=0;for(int j=s.split;j<s.last;++j)w+=C[j].w;
    u32 count=pw(w),space=s.p*s.p;
    while((space>>s.shift)>max(1u,count/3))++s.shift;
    s.offsets.assign((space>>s.shift)+2,0);
    vector<u32> raw(count);
    auto save=[&](Pair r,u32 id){u32 key=r.x*s.p+r.y;raw[id]=key;++s.offsets[(key>>s.shift)+1];};
    enumerate(s,s.split,s.last-1,{0,0},0,save,false);
    for(size_t i=1;i<s.offsets.size();++i)s.offsets[i]+=s.offsets[i-1];
    vector<u32> cursor=s.offsets;
    s.rows.resize(count);
    for(u32 i=0;i<count;++i){u32 key=raw[i];s.rows[cursor[key>>s.shift]++]={key,i};}
}
bool dyadic(const Stage&s){
    if(!s.dy)return true;
    int a=0,b=0,c=0,g=s.g[2];
    for(int j=0;j<s.last;++j){
        int id=digit[j];
        for(int k=C[j].a;k<C[j].a+C[j].w;++k,id/=3){
            int x=id%3;a+=x*U[k];b+=x*V[k];
            if(x==1){c+=W[k];int h=2*abs(W[k]);if(h)g=min(g,h&-h);}
        }
    }
    return !(a%s.g[0]||b%s.g[1]||c%g);
}
void search(int i){
    Stage&s=S[i];if(s.rows.empty())table(s);
    Pair target{0,0};
    for(int j=0;j<s.first;++j)target=sub(target,s.t[j][digit[j]],s.p);
    auto join=[&](Pair r,u32 lid){
        u32 key=r.x*s.p+r.y,h=key>>s.shift;
        bool have=false;
        for(u32 k=s.offsets[h];k<s.offsets[h+1];++k){
            const Entry e=s.rows[k];if(e.key!=key)continue;
            if(!have){setdigits(s.first,s.split,lid);have=true;}
            setdigits(s.split,s.last,e.id);
            if(!i){
                int first=-1;
                for(int j=0;j<s.last&&first<0;++j)if(digit[j]){
                    int t=digit[j];first=C[j].a;while(t%3==0){++first;t/=3;}
                }
                if(first<0||!allowFirst[first])continue;
            }
            ++s.hits;
            if(!dyadic(s))continue;
            ++s.passed;
            if(i+1<(int)S.size())search(i+1);
        }
    };
    enumerate(s,s.first,s.split-1,target,0,join,true);
}
int main(){
    int ns,na; if(scanf("%d%d%d",&D,&ns,&na)!=3)return 1;
    allowFirst.resize(4100);
    for(int j=0,k;j<na;++j){scanf("%d",&k);allowFirst[k]=1;}
    S.resize(ns);
    for(int i=0;i<ns;++i){
        auto&s=S[i];int nr;
        scanf("%d%d%d",&s.p,&s.end,&nr);
        s.start=i?S[i-1].end:D;s.first=C.size();
        chunks(s.start,s.end-nr);s.split=C.size();
        chunks(s.end-nr,s.end);s.last=C.size();
        vector<Pair>col(s.end);
        for(int k=D;k<s.end;++k)scanf("%d%d",&col[k].x,&col[k].y);
        for(int j=0;j<s.last;++j){
            vector<Pair>t(1,{0,0});
            for(int k=C[j].a;k<C[j].a+C[j].w;++k){
                int n=t.size();t.resize(3*n);
                for(int h=0;h<n;++h){
                    t[n+h]=add(t[h],col[k],s.p);t[2*n+h]=add(t[n+h],col[k],s.p);
                }
            }
            s.t.push_back(move(t));
        }
        scanf("%d%d%d",s.g,s.g+1,s.g+2);
    }
    int e=S.back().end;U.resize(e);V.resize(e);W.resize(e);
    for(int k=D;k<e;++k)scanf("%d%d%d",&U[k],&V[k],&W[k]);
    for(auto&s:S)for(int k=D;k<s.end;++k)
        if(U[k]%s.g[0]||V[k]%s.g[1]||W[k]%s.g[2])s.dy=true;
    digit.resize(C.size());search(0);
    for(auto&s:S)printf(" %llu/%llu",s.hits,s.passed);
    puts("");return 0;
}
'''

groups=[(2638,2638),(3048,3050),(406,410),(912,916),(1248,1252),
        (2416,2420),(202,206),(1674,1678),(2214,2216),
        (784,786),(2556,2556),(2572,2578)]
def inputs(d,ds,num):
    pi=bisect_right(P,n-d)-1
    ps=P[pi-num+1:pi+1][::-1]
    out=[f"{d} {len(ps)} {len(ds)}"," ".join(map(str,ds))]
    start=d
    for i,p in enumerate(ps):
        end=n-p+1
        w=end-start
        nr=min(15,(w+1)//2) if i==0 else min(w,15 if w>=28 else 13)
        assert w-nr<=19 and nr<=15 and not (d<=2050<end and d<=2048)
        out.append(f"{p} {end} {nr}")
        for k in range(d,end):
            a=B[k]*(-1 if k&1 else 1)%p
            out.append(f"{a} {a*(H-k)**2%p}")
        out.append(" ".join(map(str,G[end])))
        start=end
    out.extend(f"{U[k]} {V[k]} {W[k]}" for k in range(d,start))
    return ps,"\n".join(out)+"\n"

with TemporaryDirectory() as td:
    cc=Path(td)/"join.cpp"; exe=Path(td)/"join"
    cc.write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(cc),"-o",str(exe)],check=True)
    # Independent exhaustive enumeration of a small first-prime join.
    from itertools import product
    d=228
    ps,data=inputs(d,[228,229,230],1)
    p=ps[0];end=n-p+1
    brute=0
    for s in product(range(3),repeat=end-d):
        if not any(s[:3]):continue
        if all(sum(x*(-1)**k*B[k]*(H-k)**j for k,x in enumerate(s,d))%p==0 for j in (0,2)):
            brute+=1
    control=subprocess.check_output([exe],input=data,text=True).strip()
    assert int(control.split('/')[0])==brute
    # Nonempty control with duplicate keys and two stages, checked in Python.
    data="0 2 2\n0 1\n5 3 2\n1 2\n1 2\n4 3\n1 1 1\n7 5 2\n1 2\n2 4\n3 6\n4 1\n5 3\n1 1 1\n"+"0 0 0\n"*5
    control2=subprocess.check_output([exe],input=data,text=True).split()
    cnt=[0,0]
    for s in product(range(3),repeat=3):
        if not any(s[:2]) or (s[0]+s[1]-s[2])%5:continue
        cnt[0]+=1
        cnt[1]+=sum(sum((j+1)*v for j,v in enumerate(s+t))%7==0 for t in product(range(3),repeat=2))
    assert [int(t.split('/')[1]) for t in control2]==cnt
    print("controls (brute/compiled):",brute,control,cnt,control2,flush=True)
    start=time.monotonic(); solved=[];pending=[]
    for d,hi in groups:
        ds=list(range(d,hi+1))
        ps,data=inputs(d,ds,5)
        budget=min(55,275-(time.monotonic()-start))
        if budget<3:
            pending.extend(ds);continue
        try:
            ans=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=budget).stdout.strip()
        except subprocess.TimeoutExpired:
            pending.extend(ds);print("deferred on time:",ds,flush=True);continue
        vals=[int(s.split('/')[1]) for s in ans.split()]
        (pending if vals[-1] else solved).extend(ds)
        print("depths",ds,"primes",ps,"collisions/dyadic-compatible",ans,flush=True)
    print("newly excluded",len(solved),"still unresolved:",pending)
```
