```python
import base64, zlib, json, itertools, subprocess, shutil, time
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from collections import Counter
import numpy as np

payload = """eNqNVluW7CAI3JAfCj7X0mf2v40LCqWZm6Tno09XrAIEFf18Ph/Kgaj9hE+rIeX+I+iTWuAaWhbMJaREwghbe0ijTYVYKZx8y6dk0iN0GeQoeAxhxEkjNxxDgPLHsKAYJPokfplMLg16IntoL9yzYSOb4h2Z+1f+iaxhPKUy3uzWMuQ8a1fWmCSQ8zUHZvmJl1anYha6L0OnjfJam8tfhskyZCim+RZoHivyQV99jF3hR00NlL9pUtaSUOb1lYp+xbyyiLoPdWxWPulH7HBBcW25Wi2XksLiNycTeKMl0ZO4+h1i+sZS/CLQyDW+KV5pqZnCydcxDxvrr+1yiOTCXPK2DSDWd4IYRoXg3kmSHGm2ghYyhcZrMx17lGaOpJFEfCObDqb2OOir3wTq+s37pPf4RMpH4nrPyiSkFXFfe+XSsALJZGiIQA4eNnYi624vQvXzV12uR7d80Em5tUNeu+qd7uiuZzL3OqlDv9PWc36sR+raqVf9Cn9p+adKEvgm0eJiQi8BvTlZBwxUZflylCX0tqHdKRe7Qm4VartiPUj04nhzsX3oh3mUZXtInp3Jcv31ddxfUIipeNSNm1b/YbWM/TI9Xnd4P49ucsdfGdsAgv9JsKF9aj45mNf6i+CP3j5MpPzOr6tV9P7d4eZvUxOXE3ykwNmd5RQVK2RnhrnjxXLz1706DDF8xFwq1u3LtOfhX/yqhdNy8c7Y17PYqoLPnY1/lOI1UX1+9lxr5rPgnUSfr8+/tOuEzg3hLwRAo/jYKbsbuSJEHKNv58J8ypdi0q0wxd7Ntm1e6u5vgseRRb/TajKGCQJATJn+5cGN/81hQXGBCnktkAB6kBQFaDuiCwGWQyyGLJyixCQHJBJLPza6zY0MLQQe3j2kezqrCMaBPOpDmCOCQ643nnscHCujaYCNaAOZLrseclOW5lmT1n3s3OcgGDoaQsqQMYig4QJE4ISpj7vQUecgSqQA3CpAEFFBAQDRgSPhXwY+TDyYWQhzmya7JuBfTewrzm7L0EMkmGoXcpQwZixmAchOu3oBWyBZ2QjyHXVKyfIKqdohZXyO0hbX33M6kVYJQmZIhA5Kg6qg+YgJyAAeOgYgqvMjnTlLBBME/wm2BJYIrcg2GZMKe857biW1j7X2IaM08LRd1VyED0JHYo+1kGSkx0qAskYA+LibEKoA8ExFR8jWHi/QDNjnF8d28iyYRwlxlFiPUrJkA9lH8kYSkDcgDrYAlSBNov4FIEwE1s7RYhB8ELwQvDC8MIEtOcHXcZMvQIVLDY27wZse+Hn5x/4LPt7"""
R,B,pairs=json.loads(zlib.decompress(base64.b64decode(payload)))
C=itertools.combinations
def elems(n,m):return [i for i in range(n) if m>>i&1]
@lru_cache(None)
def skeleton(c,i):
    n=8+c
    par,long=(R,B)[c][i]
    par=sorted(par+[1<<x for x in range(n) if not any(m>>x&1 for m in par)])
    f=sorted(long+[1<<x|1<<y for x,y in C(range(n),2)
                   if not any(m>>x&1 and m>>y&1 for m in par+long)])
    return par,f

# Local owner domains test every restriction to x plus a subset of the
# other color, with or without p. A pattern is a set of disjoint secants.
@lru_cache(None)
def patterns(c,i,cap):
    n=8+c;par,f=skeleton(c,i)
    X=np.arange(1<<n);bc=np.array([v.bit_count() for v in range(1<<n)],dtype=np.int16)
    g=lambda k:np.where(k>=2,3-k,0)
    t=[bc[X&m] for m in f]
    raw=bc+sum(g(k) for k in t)
    limits=[raw+h-3+sum(g(bc[X&m]+h) for m in par) for h in (0,1)]
    penalty=[np.where(k>=2,k+1,0) for k in t]
    out=[]
    def visit(j,used,F,Z,rk):
        if F and np.all(Z[rk]<=limits[0][rk]) and np.all(Z[1:]<=limits[1][1:]):
            out.append((F,used))
        for z in range(j,len(f)):
            m=f[z]
            if not used&m and (used|m).bit_count()<=cap:
                visit(z+1,used|m,F|1<<z,Z+penalty[z],rk&((X&~m)!=0))
    visit(0,0,0,np.zeros_like(bc),bc>=2)
    return out

@lru_cache(None)
def autos(c,i):
    n=c+8;p,f=skeleton(c,i);lines=p+f
    sig=[tuple(sorted((int(m in p),m.bit_count()) for m in lines if m>>q&1))
         for q in range(n)]
    groups=[tuple(j for j in range(n) if sig[j]==s) for s in sorted(set(sig))]
    P=set(p);F=set(f);out=[]
    for perms in itertools.product(*(itertools.permutations(g) for g in groups)):
        im=[0]*n
        for g,perm in zip(groups,perms):
            for x,y in zip(g,perm):im[x]=y
        def image(m):return sum(1<<im[q] for q in elems(n,m))
        if all(image(m) in P for m in p) and all(image(m) in F for m in f):
            if im!=list(range(n)):out.append(im)
    return out

def record(i,j):
    ids=[i,j];t=[i,j]
    for c in (0,1):
        p,f=skeleton(c,ids[c]);t.extend((len(p),len(f),*p,*f))
    for c in (0,1):
        n=8+c;p,f=skeleton(c,ids[c])
        for x in range(n):
            D=patterns(1-c,ids[1-c],17-n-sum(m>>x&1 for m in f))
            t.append(len(D))
            for a,b in D:t.extend((a,b))
        A=autos(c,ids[c]);t.append(len(A))
        for im in A:t.extend(im)
    return ' '.join(map(str,t))+'\n'

cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
#include <cstdlib>
using namespace std;
using U=uint64_t;
using Clock=chrono::steady_clock;
constexpr int N=17,D=14;
struct Row{
    U w[D]{};
    void flip(int j){w[j>>6]^=U(1)<<(j&63);}
    void add(const Row&r){for(int k=0;k<D;k++)w[k]^=r.w[k];}
};
Row piv[896];bool occ[896];vector<int> hist;
bool push(Row r){
    for(int k=D-1;k>=0;k--)while(r.w[k]){
        int j=k*64+63-countl_zero(r.w[k]);
        if(!j)return false;
        if(!occ[j]){occ[j]=true;piv[j]=r;hist.push_back(j);return true;}
        r.add(piv[j]);
    }
    return true;
}
void undo(size_t s){while(hist.size()>s){occ[hist.back()]=false;hist.pop_back();}}
void reduce(Row&r){
    for(int k=D-1;k>=0;k--){
        U u=r.w[k];
        while(u){
            int b=63-countl_zero(u),j=k*64+b;
            if(occ[j])r.add(piv[j]);
            u=r.w[k]&((U(1)<<b)-1);
        }
    }
}
int constant(const Row&r){
    for(int k=1;k<D;k++)if(r.w[k])return -1;
    return r.w[0]<=1?(int)r.w[0]:-1;
}
struct L{int mask,c;};
struct Pat{U lines;int cells;};
struct Aut{int fp;U fl;array<int,N> im;};
vector<L> F;
vector<Pat> pats[N];vector<Aut> group[2];
int cls[N],cols,off[2],nl[2],vx[N][N],vy[N][N],chi[N][N][N],nv;
int chosen[64],foreign[N],ownPts[2];U assigned,required[N];
vector<array<vector<Row>,N>> rules;
uint64_t nodes,parityFails,leaves,gpFails,axioms;
Clock::time_point deadline;bool timeoutFlag;
vector<int> bits(U m){vector<int>T;while(m){T.push_back(countr_zero(m));m&=m-1;}return T;}
int color(int i){return i>=8;}
int side(int c){return c?255:((1<<17)-256);}
void cmp(Row&r,int i,int j,int id[N][N]){
    if(i==j)abort();
    if(i>j){swap(i,j);r.flip(0);}r.flip(id[i][j]);
}
Row bracket(int i,int j,int k){
    Row r;
    if(i>j){swap(i,j);r.flip(0);}if(j>k){swap(j,k);r.flip(0);}
    if(i>j){swap(i,j);r.flip(0);}
    if(k==17){cmp(r,cls[i],cls[j],vx);return r;}
    if(cls[i]!=cls[j] && cls[i]!=cls[k] && cls[j]!=cls[k]){
        r.flip(chi[i][j][k]);return r;
    }
    if(cls[i]!=cls[j]){
        if(cls[j]==cls[k]){int t=i;i=j;j=k;k=t;}
        else{int t=k;k=j;j=i;i=t;}
    }
    r.flip(0);cmp(r,i,j,vy);cmp(r,cls[i],cls[k],vx);return r;
}
void gen(vector<Row>&V,int i,int j,int h,int x,int q){
    Row r=bracket(i,j,q);r.add(bracket(h,x,q));
    r.add(bracket(i,j,17));r.add(bracket(h,x,17));V.push_back(r);
}
bool ready(){
    nv=0;
    for(int i=0;i<cols;i++)for(int j=i+1;j<cols;j++)vx[i][j]=++nv;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
        if(cls[i]==cls[j])vy[i][j]=++nv;
        for(int k=j+1;k<N;k++)if(cls[i]!=cls[j] && cls[i]!=cls[k] && cls[j]!=cls[k])
            chi[i][j][k]=++nv;
    }
    if(nv>=896 || F.size()>=64)abort();
    // Choose a line at infinity immediately before column 0 in the pencil
    // through p, and choose a vertical orientation. Both are chart choices.
    for(int j=1;j<cols;j++){Row r;cmp(r,0,j,vx);if(!push(r))abort();}
    bool fixed=false;
    for(int i=0;i<N&&!fixed;i++)for(int j=i+1;j<N;j++)if(cls[i]==cls[j]){
        Row r;cmp(r,i,j,vy);if(!push(r))abort();fixed=true;break;
    }
    rules.clear();rules.resize(F.size());
    for(auto L:F){
        auto T=bits(L.mask);vector<Row> V;
        for(int q=0;q<N;q++)if(color(q)==L.c && !(L.mask>>q&1))
            for(size_t h=0;h<T.size();h++)for(size_t k=h+1;k<T.size();k++)
                if(h||k!=1)gen(V,T[0],T[1],T[h],T[k],q);
        for(auto&r:V)if(!push(r))return false;
    }
    for(size_t l=0;l<F.size();l++){
        auto L=F[l];auto T=bits(L.mask);
        for(int x:bits(side(L.c))){
            auto&V=rules[l][x];
            for(int q=0;q<N;q++)if(q!=x && !(L.mask>>q&1)){
                for(int h:T)gen(V,T[0],T[1],h,x,q);
                if(color(q)!=L.c)
                    for(size_t h=0;h<T.size();h++)for(size_t k=h+1;k<T.size();k++)
                        if(h||k!=1)gen(V,T[0],T[1],T[h],T[k],q);
            }
            size_t s=hist.size();bool ok=true;
            for(auto&r:V)if(!push(r)){ok=false;break;}
            V.clear();
            if(ok)for(size_t z=s;z<hist.size();z++)V.push_back(piv[hist[z]]);
            else{Row r;r.flip(0);V.push_back(r);}
            undo(s);
        }
    }
    return true;
}
// Each test is the implication that three strict comparisons may not
// form either directed cycle. Equivalently, two sign differences may
// not both be zero. Iterate all forced XOR implications to a fixed point.
struct Rel{Row a,b;};
bool forcedGP(){
    int flat[N][N]{};
    for(size_t l=0;l<F.size();l++){
        int m=F[l].mask|(1<<chosen[l]);
        for(int i:bits(m))for(int j:bits(m))flat[i][j]=m;
    }
    vector<Rel> rel;
    auto triangle=[&](Row ab,Row bc,Row ac){
        ab.add(ac);bc.add(ac);ab.flip(0);bc.flip(0);
        rel.push_back({ab,bc});
    };
    for(int i=0;i<cols;i++)for(int j=i+1;j<cols;j++)for(int k=j+1;k<cols;k++){
        Row a,b,c;cmp(a,i,j,vx);cmp(b,j,k,vx);cmp(c,i,k,vx);triangle(a,b,c);
    }
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(cls[i]==cls[j])
        for(int k=j+1;k<N;k++)if(cls[i]==cls[k]){
            Row a,b,c;cmp(a,i,j,vy);cmp(b,j,k,vy);cmp(c,i,k,vy);triangle(a,b,c);
        }
    for(int q=0;q<N;q++){
        vector<int>T;int seen=0;
        for(int i=0;i<N;i++)if(cls[i]!=cls[q] && !(seen>>i&1)){
            T.push_back(i);seen|=flat[q][i]|(1<<i);
        }
        Row ord[N][N];
        for(int i:T)for(int j:T)if(i<j){
            Row r=bracket(q,i,j);cmp(r,cls[q],cls[i],vx);cmp(r,cls[q],cls[j],vx);
            reduce(r);ord[i][j]=r;
        }
        for(int i:T)for(int j:T)if(i<j)for(int k:T)if(j<k)
            triangle(ord[i][j],ord[j][k],ord[i][k]);
    }
    bool changed=true;
    while(changed){
        size_t s=hist.size();vector<Rel> next;
        for(auto &t:rel){
            axioms++;reduce(t.a);reduce(t.b);int a=constant(t.a),b=constant(t.b);
            if(a==1||b==1)continue;
            Row w=t.a;w.add(t.b);int diff=constant(w);
            if(diff==1)continue;
            if(a==0||b==0||diff==0){
                Row r=(a==0?t.b:t.a);r.flip(0);
                if(!push(r))return false;
            }else next.push_back(t);
        }
        changed=s!=hist.size();rel.swap(next);
    }
    // A surviving fixed point is deliberately NOT called a chirotope.
    return true;
}
bool dfs(int depth){
    if((++nodes&255)==0 && Clock::now()>deadline){timeoutFlag=true;return false;}
    if(depth==(int)F.size()){
        leaves++;size_t s=hist.size();bool ok=forcedGP();undo(s);
        if(!ok)gpFails++;return ok;
    }
    int dom[64]{},force[64];fill(force,force+F.size(),(1<<N)-1);
    for(int x=0;x<N;x++){
        U all=~U(0),any=0;bool ok=false;
        for(auto pat:pats[x]){
            if((pat.lines&assigned)!=required[x] || (pat.cells&foreign[x]))continue;
            ok=true;any|=pat.lines;all&=pat.lines;
        }
        if(!ok)return false;
        for(U m=any&~assigned;m;m&=m-1)dom[countr_zero(m)]|=1<<x;
        for(U m=all&~assigned;m;m&=m-1)force[countr_zero(m)]&=1<<x;
    }
    int best=-1,bscore=10000;
    for(int l=0;l<(int)F.size();l++)if(chosen[l]<0){
        dom[l]&=force[l];if(!dom[l])return false;
        int score=100*popcount((unsigned)dom[l])-popcount((unsigned)F[l].mask);
        if(score<bscore){best=l;bscore=score;}
    }
    int l=best,c=1-F[l].c,T=F[l].mask,Dx=dom[l];
    // Owner orbits of the opposite-color stabilizer of the node. Its own
    // already assigned lines are fixed individually; used owners are fixed.
    U af=assigned&(((U(1)<<nl[c])-1)<<off[c]);
    int needed=ownPts[c];
    if(depth<12){
        for(auto&A:group[c])if(!(needed&~A.fp) && !(af&~A.fl)){
            int old=Dx;for(int x:bits(old))if(A.im[x]<x && (old>>A.im[x]&1))
                Dx&=~(1<<x);
        }
    }
    U bit=U(1)<<l;
    for(int x:bits(Dx)){
        size_t s=hist.size();bool ok=true;
        for(auto&r:rules[l][x])if(!push(r)){ok=false;parityFails++;break;}
        if(ok){
            int saved=ownPts[c];ownPts[c]|=1<<x;chosen[l]=x;assigned|=bit;required[x]|=bit;
            for(int y:bits(T))foreign[y]|=1<<x;
            if(dfs(depth+1))return true;
            for(int y:bits(T))foreign[y]^=1<<x;
            required[x]^=bit;assigned^=bit;chosen[l]=-1;ownPts[c]=saved;
        }
        undo(s);if(timeoutFlag)return false;
    }
    return false;
}
int main(int argc,char**argv){
    int ms=atoi(argv[1]),i,j;
    while(cin>>i>>j){
        cols=0;F.clear();undo(0);
        for(int c=0;c<2;c++){
            off[c]=F.size();int np,nf,m;cin>>np>>nf;nl[c]=nf;
            while(np--){cin>>m;for(int x:bits(m))cls[x+c*8]=cols;cols++;}
            while(nf--){cin>>m;F.push_back({m<<(8*c),c});}
        }
        for(int c=0;c<2;c++){
            for(int x=c*8;x<c*8+8+c;x++){
                int k,m;U v;cin>>k;pats[x].clear();
                while(k--){cin>>v>>m;pats[x].push_back({v<<off[1-c],m<<((1-c)*8)});}
            }
            int k;cin>>k;group[c].clear();
            while(k--){
                Aut A{};for(int x=c*8;x<c*8+8+c;x++){
                    int z;cin>>z;A.im[x]=z+8*c;if(x==A.im[x])A.fp|=1<<x;
                }
                for(int l=off[c];l<off[c]+nl[c];l++){
                    int m=0;for(int x:bits(F[l].mask))m|=1<<A.im[x];
                    if(m==F[l].mask)A.fl|=U(1)<<l;
                }
                group[c].push_back(A);
            }
        }
        assigned=0;fill(chosen,chosen+64,-1);fill(required,required+N,0);
        fill(foreign,foreign+N,0);ownPts[0]=ownPts[1]=0;
        nodes=parityFails=leaves=gpFails=axioms=0;timeoutFlag=false;
        bool ok=ready();deadline=Clock::now()+chrono::milliseconds(ms);
        bool found=ok && dfs(0);
        cout<<i<<" "<<j<<" "<<(found?1:timeoutFlag?2:0)<<" "<<nodes<<" "<<parityFails
            <<" "<<leaves<<" "<<gpFails<<" "<<axioms;
        if(found)for(size_t z=0;z<F.size();z++)cout<<" "<<chosen[z];
        cout<<endl;
    }
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/'cover.cpp';exe=Path(d)/'cover'
    p.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++20",str(p),"-o",str(exe)],check=True)
    records={(i,j):record(i,j) for i,j,_ in pairs}
    t0=time.monotonic(); todo=sorted(records); status={}; stats={}; witnesses={}
    for ms in (230,1550,7500):
        prior=todo;todo=[]
        for k,ab in enumerate(prior):
            if time.monotonic()-t0>249:
                todo.extend(prior[k:]);break
            row=subprocess.run([str(exe),str(ms)],input=records[ab],capture_output=True,
                               text=True,check=True).stdout.split()
            i,j,q,n,fail,L,gp,ax,*w=map(int,row)
            assert ab==(i,j)
            status[ab]=q;stats[ab]=(n,fail,L,gp,ax)
            if q==1:witnesses[ab]=w
            if q==2:todo.append(ab)
        print("budget ms",ms,"exhausted / GP fixed points / interrupted",
              [list(status.values()).count(q) for q in range(3)],
              "elapsed",round(time.monotonic()-t0,1),flush=True)
        if not todo or time.monotonic()-t0>249:break
    print("last-pass-per-pair totals nodes/parity-fail/leaves/GP-fail/triangle-tests",
          [sum(z[k] for z in stats.values()) for k in range(5)])
    print("remaining catalog-local pairs",[(i,j,q) for (i,j),q in sorted(status.items()) if q])
    print("first fixed point per surviving pair",list(witnesses.items())[:12])
```
