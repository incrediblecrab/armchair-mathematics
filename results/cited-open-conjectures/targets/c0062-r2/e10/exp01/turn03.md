```python
import base64, zlib
lib = r"""
from collections import Counter
from functools import cache
from itertools import accumulate,product
from math import comb
from pathlib import Path
import tempfile, subprocess, time

@cache
def parts(n,c=16):
    return ((),) if not n else tuple((a,)+p for a in range(min(c,n),0,-1) for p in parts(n-a,a))
P=parts(16)
@cache
def pref(p): return tuple(accumulate(p+(0,)*(16-len(p))))
@cache
def dom(p,r): return all(x>=y for x,y in zip(pref(p),pref(r)))
def strict(p,r): return len(p)<len(r) and all(x>y for x,y in zip(pref(p)[:len(r)-1],pref(r)))
@cache
def conj(p): return tuple(sum(a>=j for a in p) for j in range(1,1+max(p,default=0)))
@cache
def hooks(p):
    return Counter((w-j,conj(p)[j-1]-i) for i,w in enumerate(p) for j in range(1,w+1))
def red(p,r):
    w,N=p[0],len(r)
    if w*N>=32:return False
    s=tuple(w-v for v in reversed(p+(0,)*(N-len(p))) if v<w)
    return not (hooks(s)-hooks(p))
@cache
def strips(p,h):
    return tuple(tuple(i for i in v if i) for v in product(*(range(b,a+1) for a,b in zip(p,p[1:]+(0,)))) if sum(v)==sum(p)-h)
@cache
def weight(p,v):
    D=hooks(p).copy();D.subtract(hooks(v))
    for i,w in enumerate(v):
        if p[i]==w:continue
        for j in range(1,w+1):
            if conj(v)[j-1]!=conj(p)[j-1]:continue
            l=conj(v)[j-1]-1-i
            a,b=w-j,p[i]-j
            D[a,l+1]+=1;D[a+1,l]-=1
            D[b,l+1]-=1;D[b+1,l]+=1
    assert D[0,0]==0
    return tuple(sorted((a,b,e) for (a,b),e in D.items() if e))
def run(plugin,lo=0,hi=231):
    start=time.monotonic()
    with tempfile.TemporaryDirectory(prefix="m16-") as tmp:
        path=Path(tmp);weights={};states={};rows=[]
        def visit(p,r):
            if (p,r) in states:return states[p,r]
            ch=[]
            if r:
                for v in strips(p,r[0]):
                    if dom(v,r[1:]):
                        z=weight(p,v);wi=weights.setdefault(z,len(weights))
                        ch.append((visit(v,r[1:]),wi))
            idx=len(rows);states[p,r]=idx
            rows.append((1+sum(comb(w,2) for w in p),1+sum((i+1)*w for i,w in enumerate(p)),ch))
            return idx
        for p in P:
            for r in P:
                if dom(p,r):visit(p,r)
        with (path/'in').open('w') as f:
            def wr(*args):print(*args,file=f)
            wr(len(weights),len(rows),len(P),lo,hi)
            for z in weights:wr(len(z),*(n for tr in z for n in tr))
            for q,t,ch in rows:wr(q,t,len(ch),*(n for v in ch for n in v))
            for p in P:
                hs=[b for (a,b),e in hooks(p).items() if a==0 for _ in range(e)]
                assert len(hs)==len(p)
                wr(len(hs),*hs)
                for r in P:
                    wr(states.get((p,r),-1),int(strict(p,r))*(1+int(red(p,r))))
        (path/'x.cpp').write_text(CPP.replace('PLUGIN',plugin))
        subprocess.run(['c++','-std=c++17','-O3','-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all',str(path/'x.cpp'),'-o',str(path/'x')],check=True)
        with (path/'in').open('rb') as f:subprocess.run([str(path/'x')],stdin=f,check=True)
    print("seconds",round(time.monotonic()-start,2),flush=True)

CPP=r'''
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <map>
#include <array>
#include <string>
using namespace std;
using I=int64_t;using Z=__int128_t;
struct F{int a,b,e;};
struct V{int Q=0,T=0;vector<I> c;};
int rd(){int x;if(scanf("%d",&x)!=1)abort();return x;}
void trim(V &v){
    int T=1;
    for(int a=0;a<v.Q;a++)for(int b=v.T-1;b>=T;b--)if(v.c[a*v.T+b]){T=b+1;break;}
    if(T!=v.T){for(int a=1;a<v.Q;a++)for(int b=0;b<T;b++)v.c[a*T+b]=v.c[a*v.T+b];v.c.resize(v.Q*T);v.T=T;}
}
void apply(V &v,int a,int b,bool mul){
    if(a>=v.Q||b>=v.T)return;
    int off=a*v.T+b;
    if(mul){
        for(int i=v.Q-1;i>=a;i--)for(int k=(i+1)*v.T-1;k>=i*v.T+b;k--)v.c[k]-=v.c[k-off];
    }else{
        for(int i=a;i<v.Q;i++)for(int k=i*v.T+b;k<(i+1)*v.T;k++)v.c[k]+=v.c[k-off];
    }
}
V widen(const V &v,int Q,int T){
    V u{Q,T,vector<I>(Q*T)};
    for(int a=0;a<min(Q,v.Q);a++)copy_n(&v.c[a*v.T],min(v.T,T),&u.c[a*T]);
    return u;
}
void exactdiv(V &v,int b){
    apply(v,0,b,false);
    for(int a=0;a<v.Q;a++)for(int j=max(0,v.T-b);j<v.T;j++)assert(v.c[a*v.T+j]==0);
    trim(v);
}
string dec(Z x){
    if(x<0)return "-"+dec(-x);
    string s;do{s+=char(48+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;
}
PLUGIN
int main(){
    int nw=rd(),ns=rd(),N=rd(),lo=rd(),hi=rd();
    vector<vector<F>> ws(nw);
    for(auto &w:ws){
        int n=rd();while(n--){int a=rd(),b=rd(),e=rd();w.push_back({a,b,e});}
        stable_sort(w.begin(),w.end(),[](F x,F y){return x.e>y.e;});
    }
    vector<V> dp(ns);
    for(int s=0;s<ns;s++){
        int Q=rd(),T=rd(),n=rd();V &u=dp[s];u={Q,T,vector<I>(Q*T)};
        if(!n){assert(Q*T==1);u.c[0]=1;}
        while(n--){
            int h=rd(),w=rd();V x=widen(dp[h],Q,T);
            for(F f:ws[w])for(int j=0;j<abs(f.e);j++)apply(x,f.a,f.b,f.e>0);
            for(int j=0;j<Q*T;j++)u.c[j]+=x.c[j];
        }
        trim(u);
    }
    vector<vector<int>> idx(N,vector<int>(N)),flag=idx;
    vector<vector<vector<pair<int,I>>>> H(N,vector<vector<pair<int,I>>>(N));
    vector<int>L(N);
    for(int i=0;i<N;i++){
        L[i]=rd();vector<int> hs(L[i]);for(int &b:hs)b=rd();
        for(int j=0;j<N;j++){
            int h=idx[i][j]=rd();flag[i][j]=rd();if(h<0)continue;
            const V &x=dp[h];V u=widen(x,1,x.T);
            for(int b:hs)exactdiv(u,b);
            for(int b=0;b<u.T;b++)if(u.c[b])H[i][j].push_back({b,u.c[b]});
            assert(!H[i][j].empty());
            if(i==j)assert(u.T==1&&u.c[0]==1);
        }
    }
    for(int i=lo;i<hi;i++){
        vector<V> A(N);
        for(int j=i;j<N;j++){
            int h=idx[i][j];if(h<0)continue;
            const V &J=dp[h];int T=J.T;
            for(int z=i;z<j;z++)if(A[z].Q&&!H[z][j].empty())T=max(T,A[z].T+H[z][j].back().first);
            V u=widen(J,J.Q,T);
            for(int z=i;z<j;z++){
                const V &v=A[z];if(!v.Q)continue;
                for(auto [b,c]:H[z][j])for(int a=0;a<v.Q;a++){
                    I *dst=&u.c[a*T+b];const I *src=&v.c[a*v.T];
                    for(int e=0;e<v.T;e++)dst[e]-=c*src[e];
                }
            }
            trim(u);A[j]=move(u);V R=A[j];
            if(i!=j)for(int b=0;b<R.T;b++)assert(!R.c[b]);
            for(int f=0;f<L[j];f++)exactdiv(R,1);
            paircheck(i,j,flag[i][j],16-L[j],R);
        }
    }
    endcheck();
}
'''
"""
print("REUSABLE_LIB",base64.b64encode(zlib.compress(lib.encode(),9)).decode(),flush=True)
exec(lib)
run(r'''
long long counts[3]={},terms[3]={},pos[4]={},gaps[4]={},bad[4]={},notmonic[4]={};
Z peak[4]={};
void paircheck(int i,int j,int f,int m,const V &r){
    counts[f]++;terms[f]+=count_if(r.c.begin(),r.c.end(),[](I x){return x!=0;});
    if(!f)return;
    for(int k=2;k<=3;k++){
        vector<Z> x((r.Q-1)*k+r.T);
        for(int a=0;a<r.Q;a++)for(int b=0;b<r.T;b++)x[k*a+b]+=r.c[a*r.T+b];
        for(int s=0;s<m;s++){partial_sum(x.begin(),x.end(),x.begin());assert(x.back()==0);x.pop_back();}
        while(!x.empty()&&x.back()==0)x.pop_back();
        assert(!x.empty());notmonic[k]+=x.back()!=1;
        bool started=false;
        for(int d=0;d<(int)x.size();d++){Z c=x[d];if(c)started=true;
            if(c<0&&bad[k]++==0)printf("first negative: i=%d j=%d k=%d d=%d c=%s\n",i,j,k,d,dec(c).c_str());
            if(c>0)pos[k]++;if(started&&!c)gaps[k]++;
            peak[k]=max(peak[k],c);
        }
    }
}
void endcheck(){
    for(int f=0;f<3;f++)printf("flag=%d pairs=%lld R-terms=%lld\n",f,counts[f],terms[f]);
    for(int k=2;k<=3;k++)printf("strict k=%d positive=%lld neg=%lld gaps=%lld nonmonic=%lld max=%s\n",
        k,pos[k],bad[k],gaps[k],notmonic[k],dec(peak[k]).c_str());
}
''')
```
