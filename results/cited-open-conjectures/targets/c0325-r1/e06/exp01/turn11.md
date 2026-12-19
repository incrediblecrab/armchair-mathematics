```python
from itertools import combinations as C, permutations, product
from functools import lru_cache as cache
from collections import defaultdict, Counter
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json, shutil, subprocess, time
import numpy as np

# Rebuild from definitions instead of depending on a copied binary payload.
start=time.monotonic()
pc=int.bit_count
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def lines(n,L):
    taken={ij for m in L for ij in C(bits(m),2)}
    return tuple(L)+tuple(1<<i|1<<j for i,j in C(range(n),2) if (i,j) not in taken)
def ext(n,L):
    A=lines(n,L)
    def rec(j,m,T):
        yield tuple(sorted([x for x in L if x not in T]+[x|1<<n for x in T]))
        for z in range(j,len(A)):
            if not m&A[z]:yield from rec(z+1,m|A[z],T+(A[z],))
    yield from rec(0,0,())
def sig(n,L,mark):
    I=[[] for _ in range(n)];M=[[0]*n for _ in range(n)]
    for m in L:
        T=tuple(bits(m))
        for i in T:
            I[i].append(T)
            for j in T:
                if i!=j:M[i][j]=m
    col=tuple(int(mark and j==n-1) for j in range(n))
    while True:
        s=tuple((col[i],tuple(sorted(tuple(sorted(col[j] for j in T)) for T in I[i]))) for i in range(n))
        D={a:k for k,a in enumerate(sorted(set(s)))};c=tuple(D[x] for x in s)
        if len(set(col))==len(D):return tuple(sorted(s)),(c,M)
        col=c
def iso(A,B):
    c,P=A;d,Q=B;n=len(c);J=[[j for j in range(n) if c[i]==d[j]] for i in range(n)]
    O=sorted(range(n),key=lambda i:(len(J[i]),-sum(map(bool,P[i]))));f=[0]*n
    def rec(k,m):
        if k==n:return True
        i=O[k]
        for j in J[i]:
            if m>>j&1:continue
            for z,h in enumerate(O[:k]):
                a=P[i][h];b=Q[j][f[h]]
                if pc(a)!=pc(b) or (a and any(((a>>q)^(b>>f[q]))&1 for q in O[:z])):break
            else:
                f[i]=j
                if rec(k+1,m|1<<j):return True
        return False
    return rec(0,0)
def unique(n,src,marked=False):
    G=defaultdict(list)
    for L in src:
        k,A=sig(n,L,marked)
        if not any(iso(A,B) for B in G[k]):
            G[k].append(A);yield L
def sk(n,L):
    q=1<<n;P=[m^q for m in L if m&q]
    P.extend(1<<i for i in bits((q-1)^sum(P)))
    F=[m for m in lines(n,[m for m in L if not m&q]) if not any(m&g==m for g in P)]
    return tuple(sorted(P)),tuple(sorted(F))
def admiss(n,s):
    return len(s[1])>=17-n and all(sum(m>>i&1 for m in s[1])<=15-n for i in range(n))
def profile(s):return tuple(tuple(sorted(Counter(map(pc,a)).items())) for a in s)
S={};G={};base=[()]
for n in range(2,9):
    base=list(unique(n+1,(E for L in base for E in ext(n,L))))
    k=n+1
    if k in (8,9):
        S[k]=[sk(k,E) for L in base for E in unique(k+1,(T for T in ext(k,L) if admiss(k,sk(k,T))),True)]
        G[k]=defaultdict(list)
        for i,s in enumerate(S[k]):G[k][profile(s)].append(i)
def cn(n,k):return comb(n,k) if 0<=k<=n else 0
def g(m):return 3-m if m>=2 else 0
tests=[(u,v,h) for h in (0,1) for u in range(2-h,9) for v in range(2-h,10)]
@cache(None)
def line(a,b,hp):
    return np.array([sum(g(i+j+h*hp)*cn(a,i)*cn(8-a,u-i)*cn(b,j)*cn(9-b,v-j)
              for i in range(a+1) for j in range(b+1)) for u,v,h in tests],dtype=np.int32)
o=line(1,1,0)
def contrib(n,pr):
    return sum(c*(line(k,0,1) if n==8 else line(0,k,1)) for k,c in pr[0])+sum(
        c*((line(k,1,0) if n==8 else line(1,k,0))-k*o) for k,c in pr[1])
P={n:list(G[n]) for n in S};V={n:np.stack([contrib(n,p) for p in P[n]]) for n in S}
off=72*o-np.array([3*cn(8,u)*cn(9,v) for u,v,h in tests])
@cache(None)
def mono(n,i):
    a,f=S[n][i];L=[m|1<<n for m in a]+list(f)
    X=np.arange(1<<(n+1),dtype=np.int32);bc=np.array([pc(int(j)) for j in X],dtype=np.int16)
    score=sum(np.where((k:=bc[X&m])>=2,3-k,0) for m in L)
    rank=bc>=3
    for m in L:rank&=(X&~m)!=0
    return np.all(score[rank]>=3)
pairs=[(i,j) for a,row in enumerate(V[8]) for b in np.flatnonzero(np.all(V[9]+row+off>=0,axis=1))
       for i in G[8][P[8][a]] if mono(8,i) for j in G[9][P[9][b]] if mono(9,j)]
todo=[(i,j) for i,j in pairs if max(map(pc,S[8][i][0]))!=6 and max(map(pc,S[9][j][0])) not in (5,6)]
assert (len(pairs),len(todo))==(3609,2001)
print("Rebuilt 2001 pairs outside previously exhausted large marked classes.",flush=True)

@cache(None)
def patterns(n,i,cap):
    par,f=S[n][i];X=np.arange(1<<n);bc=np.array(list(map(pc,range(1<<n))),dtype=np.int16)
    g=lambda k:np.where(k>=2,3-k,0)
    t=[bc[X&m] for m in f];raw=bc+sum(g(k) for k in t)
    lim=[raw+h-3+sum(g(bc[X&m]+h) for m in par) for h in (0,1)]
    loss=[np.where(k>=2,k+1,0) for k in t];out=[]
    def visit(j,used,F,Z,rk):
        if F and np.all(Z[rk]<=lim[0][rk]) and np.all(Z[1:]<=lim[1][1:]):
            out.append((F,used))
        for z in range(j,len(f)):
            m=f[z]
            if not m&used and pc(m|used)<=cap:
                visit(z+1,used|m,F|1<<z,Z+loss[z],rk&((X&~m)!=0))
    visit(0,0,0,np.zeros_like(bc),bc>=2)
    return out
@cache(None)
def autos(n,i):
    p,f=S[n][i];sig=[tuple(sorted((int(m in p),pc(m)) for m in p+f if m>>q&1)) for q in range(n)]
    blocks=[tuple(j for j in range(n) if sig[j]==s) for s in sorted(set(sig))]
    P=set(p);F=set(f);out=[]
    for perms in product(*(permutations(a) for a in blocks)):
        im=[0]*n
        for a,b in zip(blocks,perms):
            for x,y in zip(a,b):im[x]=y
        def image(m):return sum(1<<im[q] for q in bits(m))
        if im!=list(range(n)) and all(image(m) in P for m in p) and all(image(m) in F for m in f):out.append(im)
    return out
@cache(None)
def record(i,j):
    t=[i,j]
    for n,z in ((8,i),(9,j)):
        a,b=S[n][z];t.extend((len(a),len(b),*a,*b))
    for n,z,other in ((8,i,j),(9,j,i)):
        f=S[n][z][1]
        for x in range(n):
            D=patterns(17-n,other,17-n-sum(m>>x&1 for m in f))
            if not D:return None
            t.append(len(D))
            for a,b in D:t.extend((a,b))
        A=autos(n,z);t.append(len(A))
        for im in A:t.extend(im)
    return ' '.join(map(str,t))+'\n'

cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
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
U nodes,parityFails,leaves,gpFails,axioms,gpBranches;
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
struct Rel{Row a,b;};
// Require a OR b, where both are affine linear forms over F2.
bool disjunctions(vector<Rel> rel){
    if(Clock::now()>deadline){timeoutFlag=true;return false;}
    for(;;){
        size_t s=hist.size();vector<Rel> next;
        for(auto&t:rel){
            axioms++;reduce(t.a);reduce(t.b);int a=constant(t.a),b=constant(t.b);
            if(a==1||b==1)continue;
            Row w=t.a;w.add(t.b);int diff=constant(w);
            if(diff==1)continue;
            if(a==0||b==0||diff==0){
                Row r=(a==0?t.b:t.a);r.flip(0);
                if(!push(r))return false;
            }else next.push_back(t);
        }
        rel.swap(next);
        if(rel.empty())return true;
        if(s==hist.size())break;
    }
    gpBranches++;Row r=rel.back().a;size_t s=hist.size();
    // Branching here is necessary: a propagation fixed point alone is not SAT.
    r.flip(0);if(push(r) && disjunctions(rel))return true;
    undo(s);if(timeoutFlag)return false;
    r.flip(0);if(push(r) && disjunctions(rel))return true;
    undo(s);return false;
}
int flat[18][18];
bool orient(){
    fill(&flat[0][0],&flat[0][0]+18*18,0);
    for(size_t l=0;l<F.size();l++){
        int m=F[l].mask|(1<<chosen[l]);
        for(int i:bits(m))for(int j:bits(m))flat[i][j]=m;
    }
    for(int i=0;i<N;i++){
        int m=1<<17;for(int j=0;j<N;j++)if(cls[i]==cls[j])m|=1<<j;
        for(int j:bits(m))flat[j][i]=flat[i][j]=m;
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
    return disjunctions(std::move(rel));
}
string signs;
void certify(){
    Row sol;sol.flip(0);
    auto eval=[&](const Row&r){
        int z=0;for(int k=0;k<D;k++)z^=popcount(sol.w[k]&r.w[k])&1;return z;
    };
    for(int j=1;j<=nv;j++)if(occ[j] && eval(piv[j]))sol.flip(j);
    int s[18][18][18]{};signs.clear();
    for(int i=0;i<18;i++)for(int j=i+1;j<18;j++)for(int k=j+1;k<18;k++){
        int v=(flat[i][j]>>k&1)?0:(eval(bracket(i,j,k))?-1:1);
        s[i][j][k]=s[j][k][i]=s[k][i][j]=v;
        s[j][i][k]=s[i][k][j]=s[k][j][i]=-v;
        signs.push_back(v==0?'0':v<0?'-':'+');
    }
    for(int q=0;q<18;q++)for(int a=0;a<18;a++)if(a!=q)
        for(int b=a+1;b<18;b++)if(b!=q)for(int c=b+1;c<18;c++)if(c!=q)
            for(int d=c+1;d<18;d++)if(d!=q){
                int u=s[q][a][b]*s[q][c][d],v=-s[q][a][c]*s[q][b][d],w=s[q][a][d]*s[q][b][c];
                if((u||v||w) && !(min({u,v,w})<0 && max({u,v,w})>0))abort();
            }
}
bool dfs(int depth){
    if((++nodes&255)==0 && Clock::now()>deadline){timeoutFlag=true;return false;}
    if(depth==(int)F.size()){
        leaves++;size_t s=hist.size();bool ok=orient();
        if(ok)certify();else if(!timeoutFlag)gpFails++;
        undo(s);return ok;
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
    U af=assigned&(((U(1)<<nl[c])-1)<<off[c]);
    if(depth<12){
        for(auto&A:group[c])if(!(ownPts[c]&~A.fp) && !(af&~A.fl)){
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
        nodes=parityFails=leaves=gpFails=axioms=gpBranches=0;timeoutFlag=false;
        bool ok=ready();deadline=Clock::now()+chrono::milliseconds(ms);
        bool found=ok && dfs(0);
        cout<<i<<" "<<j<<" "<<(found?1:timeoutFlag?2:0)<<" "<<nodes<<" "<<parityFails
            <<" "<<leaves<<" "<<gpFails<<" "<<axioms<<" "<<gpBranches;
        if(found){for(size_t z=0;z<F.size();z++)cout<<" "<<chosen[z];cout<<" "<<signs;}
        cout<<endl;
    }
}
'''
def compact(n,i):
    a,b=S[n][i];return [[m for m in a if pc(m)>1],[m for m in b if pc(m)>2]]
with TemporaryDirectory() as d:
    p=Path(d)/'cover.cpp';exe=Path(d)/'cover';p.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++20",str(p),"-o",str(exe)],check=True)
    records={ab:r for ab in todo if (r:=record(*ab)) is not None}
    print("Nonempty local pattern domains",len(records),"elapsed",round(time.monotonic()-start,1),flush=True)
    status={ab:2 for ab in records};stats={};witness={}
    for ms,batch in ((90,35),(600,10),(3200,2),(14000,1)):
        pending=[ab for ab in sorted(status) if status[ab]==2]
        for k in range(0,len(pending),batch):
            if time.monotonic()-start>267:break
            chunk=pending[k:k+batch]
            out=subprocess.run([str(exe),str(ms)],input=''.join(records[ab] for ab in chunk),
                               capture_output=True,text=True,check=True)
            rows=out.stdout.splitlines();assert len(rows)==len(chunk)
            for ab,row in zip(chunk,rows):
                data=row.split();i,j,q,*ss=map(int,data[:9]);assert ab==(i,j)
                status[ab]=q;stats[ab]=ss
                if q==1:
                    witness[ab]=data[9:]
                    print("Verified 42840 GP relations",ab,compact(8,i),compact(9,j),witness[ab],flush=True)
        print("Budget",ms,"no-cover / certified chirotope / unresolved",len(todo)-sum(q!=0 for q in status.values()),
              sum(q==1 for q in status.values()),sum(q==2 for q in status.values()),
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if not any(q==2 for q in status.values()) or time.monotonic()-start>267:break
    print("Last runs: nodes/parity-fail/full-covers/GP-fail/triangle-tests/GP-branches",
          [sum(z[k] for z in stats.values()) for k in range(6)])
    active=[(i,j) for (i,j),q in sorted(status.items()) if q]
    print("Remaining explicit skeleton dictionaries: key = deterministic reconstruction index")
    for e,n in enumerate((8,9)):
        print(n,{z:compact(n,z) for z in sorted({p[e] for p in active})})
    print("Remaining pairs:",active)
```
