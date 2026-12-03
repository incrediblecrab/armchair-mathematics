```python
from itertools import combinations as C
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, numpy as np, time

# Test alternate owners incrementally. A chosen finite line L fixes parity
# equations for ALL q outside L. Thus a contradictory row excludes every
# completion of the partial assignment, not just one completed cover.
cpp=r'''
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
constexpr int N=17,P=17,D=14;
struct Row{
    array<uint64_t,D> w{};
    void flip(int j){w[j>>6]^=1ULL<<(j&63);}
    void add(const Row& r){for(int i=0;i<D;i++)w[i]^=r.w[i];}
};
Row piv[896];bool occupied[896];vector<int> hist;
bool push(Row r){
    for(int k=D-1;k>=0;k--)while(r.w[k]){
        int j=k*64+63-countl_zero(r.w[k]);
        if(!j)return false; // constant 1
        if(!occupied[j]){piv[j]=r;occupied[j]=true;hist.push_back(j);return true;}
        r.add(piv[j]);
    }
    return true;
}
void undo(size_t s){while(hist.size()>s){occupied[hist.back()]=false;hist.pop_back();}}
struct Line{int mask,col;};
vector<Line> lines;
vector<array<vector<Row>,N>> rules;
int cls[N],cols,idx[18][18][18],vx[N][N],vy[N][N],counter;
int used[N],witness[N],chosen[80],nlines;
uint64_t nodes,covers,contrad,dead,tests;
bool interrupted;Clock::time_point deadline;
vector<int> bits(int m){vector<int> v;while(m){v.push_back(countr_zero((unsigned)m));m&=m-1;}return v;}
int color(int i){return i>=8;}
int side(int l){return lines[l].col==0?((1<<17)-(1<<8)):255;}
// Every finite point can be reoriented into a common affine chart.
// Use p=(0,1,0). Signs are bits for negative determinants; constant bit 0
// is the sign flip. X,Y denote column and within-column order comparisons.
void cmp(Row& r,int a,int b,int ids[N][N]){
    if(a>b){swap(a,b);r.flip(0);}r.flip(ids[a][b]);
}
void bracket(Row& r,int i,int j,int k){
    int a[3]={i,j,k};
    for(int x=0;x<3;x++)for(int y=x+1;y<3;y++)if(a[x]>a[y]){swap(a[x],a[y]);r.flip(0);}
    i=a[0];j=a[1];k=a[2];
    if(k==P){cmp(r,cls[i],cls[j],vx);return;}
    if(cls[i]!=cls[j] && cls[i]!=cls[k] && cls[j]!=cls[k]){r.flip(idx[i][j][k]);return;}
    if(cls[i]!=cls[j]){
        if(cls[j]==cls[k]){int t=i;i=j;j=k;k=t;}
        else{int t=k;k=j;j=i;i=t;}
    }
    // det(i,j,k)=-(y_j-y_i)(x_k-x_i) if i,j share a column.
    r.flip(0);cmp(r,i,j,vy);cmp(r,cls[i],cls[k],vx);
}
void gen(vector<Row>& out,int i,int j,int a,int b,int q){
    Row r;
    bracket(r,i,j,q);bracket(r,a,b,q);
    bracket(r,i,j,P);bracket(r,a,b,P);
    out.push_back(r);
}
bool prepare(){
    counter=0;
    for(int i=0;i<cols;i++)for(int j=i+1;j<cols;j++)vx[i][j]=++counter;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
        if(cls[i]==cls[j])vy[i][j]=++counter;
        for(int k=j+1;k<N;k++)if(cls[i]!=cls[j] && cls[i]!=cls[k] && cls[j]!=cls[k])
            idx[i][j][k]=++counter;
    }
    if(counter>=D*64)abort();
    rules.clear();rules.resize(nlines);
    for(int l=0;l<nlines;l++){
        auto T=bits(lines[l].mask);int i=T[0],j=T[1];
        // Unconditional own-line equations. Separate optional equations
        // because an unassigned opposite point might be its future owner.
        for(int q=0;q<N;q++)if(color(q)==lines[l].col && !(lines[l].mask>>q&1)){
            vector<Row> U;
            for(int u=0;u<(int)T.size();u++)for(int v=u+1;v<(int)T.size();v++)
                if(u||v!=1)gen(U,i,j,T[u],T[v],q);
            for(auto& r:U)if(!push(r))return false;
        }
    }
    for(int l=0;l<nlines;l++){
        auto T=bits(lines[l].mask);int i=T[0],j=T[1];
        for(int x:bits(side(l))){
            auto& out=rules[l][x];
            for(int q=0;q<N;q++)if(q!=x && !(lines[l].mask>>q&1)){
                for(int h:T)gen(out,i,j,h,x,q);
                if(color(q)!=lines[l].col)
                    for(int u=0;u<(int)T.size();u++)for(int v=u+1;v<(int)T.size();v++)
                        if(u||v!=1)gen(out,i,j,T[u],T[v],q);
            }
            // Reduce against the unconditional basis once. Compress each
            // implication by keeping only its independent rows.
            size_t s=hist.size();
            bool ok=true;
            for(auto& r:out)if(!push(r)){ok=false;break;}
            out.clear();
            if(ok){for(size_t z=s;z<hist.size();z++)out.push_back(piv[hist[z]]);}
            else{Row r;r.flip(0);out.push_back(r);}
            undo(s);
        }
    }
    return true;
}
bool dfs(int depth){
    if((++nodes&63)==0 && Clock::now()>deadline){interrupted=true;return false;}
    if(depth==nlines){
        for(int q=0;q<N;q++)if(!witness[q])return false;
        covers++;return true;
    }
    int best=-1,bdom=0,bscore=999999,canOwn=0,left[2]={},missing[2]={};
    for(int q=0;q<N;q++)if(!witness[q])missing[color(q)]++;
    for(int l=0;l<nlines;l++)if(chosen[l]<0){
        int T=lines[l].mask,dom=0;
        for(int x:bits(side(l)))if(!(used[x]&T)){
            bool ok=true;
            // Each unassigned own-color secant through x still needs a
            // DISTINCT unused opposite, beyond the cells about to be used.
            int need=0;
            for(int k=0;k<nlines;k++)if(chosen[k]<0 && (lines[k].mask>>x&1))need++;
            if(popcount((unsigned)(used[x]|T))+need>(color(x)?8:9))ok=false;
            if(ok)dom|=1<<x;
        }
        if(!dom){dead++;return false;}
        int c=1-lines[l].col;left[c]++;
        canOwn|=dom;
        int score=100*popcount((unsigned)dom)-popcount((unsigned)T);
        if(score<bscore){best=l;bscore=score;bdom=dom;}
    }
    if(left[0]<missing[0] || left[1]<missing[1])return false;
    for(int i=0;i<N;i++)if(!witness[i] && !(canOwn>>i&1))return false;
    int l=best,T=lines[l].mask,c=1-lines[l].col;
    for(int x:bits(bdom)){
        if(witness[x] && left[c]==missing[c])continue;
        size_t s=hist.size();bool ok=true;
        for(auto& r:rules[l][x]){tests++;if(!push(r)){ok=false;contrad++;break;}}
        if(ok){
            chosen[l]=x;witness[x]++;used[x]^=T;
            for(int y:bits(T))used[y]^=1<<x;
            if(dfs(depth+1))return true;
            for(int y:bits(T))used[y]^=1<<x;
            used[x]^=T;witness[x]--;chosen[l]=-1;
        }
        undo(s);if(interrupted)return false;
    }
    return false;
}
int main(int argc,char**argv){
    int ms=atoi(argv[1]);int nr,nb,idr,idb,par,fin,mask;
    while(cin>>idr>>idb){
        cols=0;lines.clear();
        for(int c=0;c<2;c++){
            cin>>par>>fin;
            while(par--){cin>>mask;for(int x:bits(mask))cls[x+8*c]=cols;cols++;}
            while(fin--){cin>>mask;lines.push_back({mask<<(8*c),c});}
        }
        nlines=lines.size();fill(used,used+N,0);fill(witness,witness+N,0);
        fill(chosen,chosen+nlines,-1);undo(0);
        nodes=covers=contrad=dead=tests=0;interrupted=false;
        bool ok=prepare();deadline=Clock::now()+chrono::milliseconds(ms);
        bool sat=ok && dfs(0);
        cout<<idr<<" "<<idb<<" "<<(sat?1:interrupted?2:0)<<" "<<nodes<<" "<<contrad<<" "<<tests;
        if(sat)for(int l=0;l<nlines;l++)cout<<" "<<chosen[l];
        cout<<endl;
    }
}
'''

pc=int.bit_count
def bits(m):
    while m:
        v=m&-m;yield v.bit_length()-1;m-=v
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
@lru_cache(None)
def line(a,b,hp):
    return np.array([sum(g(i+j+h*hp)*cn(a,i)*cn(8-a,u-i)*cn(b,j)*cn(9-b,v-j)
              for i in range(a+1) for j in range(b+1)) for u,v,h in tests],dtype=np.int32)
o=line(1,1,0)
def contrib(n,pr):
    return sum(c*(line(k,0,1) if n==8 else line(0,k,1)) for k,c in pr[0])+sum(
        c*((line(k,1,0) if n==8 else line(1,k,0))-k*o) for k,c in pr[1])
P={n:list(G[n]) for n in S};V={n:np.stack([contrib(n,p) for p in P[n]]) for n in S}
off=72*o-np.array([3*cn(8,u)*cn(9,v) for u,v,h in tests])
@lru_cache(None)
def mono(n,i):
    a,f=S[n][i];L=[m|1<<n for m in a]+list(f)
    X=np.arange(1<<(n+1),dtype=np.int32);bc=np.array([pc(int(j)) for j in X],dtype=np.int16)
    counts=[bc[X&m] for m in L];score=sum(np.where(k>=2,3-k,0) for k in counts)
    rank=bc>=3
    for m in L:rank&=(X&~m)!=0
    return np.all(score[rank]>=3)
pairs=[(i,j) for a,row in enumerate(V[8]) for b in np.flatnonzero(np.all(V[9]+row+off>=0,axis=1))
       for i in G[8][P[8][a]] if mono(8,i) for j in G[9][P[9][b]] if mono(9,j)]
# Already exhaustively excluded in turns 7-8: six in either marked group,
# or five in the nine-point marked group. Do not silently drop any larger.
def excluded(n,i):
    M=max(map(pc,S[n][i][0]))
    return M==6 or (n==9 and M==5)
todo=[(i,j) for i,j in pairs if not excluded(8,i) and not excluded(9,j)]
print("input / after prior universal exclusions",len(pairs),len(todo),flush=True)
def record(i,j):
    t=[i,j]
    for n,z in ((8,i),(9,j)):
        a,b=S[n][z];t.extend((len(a),len(b),*a,*b))
    return ' '.join(map(str,t))+'\n'
def compact(n,i):
    a,b=S[n][i];return ([m for m in a if pc(m)>1],[m for m in b if pc(m)>2])
with TemporaryDirectory() as d:
    p=Path(d)/'search.cpp';x=Path(d)/'search';p.write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++20","-O3","-march=native",str(p),"-o",str(x)],check=True)
    t0=time.monotonic(); counts=Counter();out=[];total=np.zeros(3,dtype=np.int64)
    budget=max(12,min(240,185000//max(len(todo),1)))
    for k in range(0,len(todo),60):
        rows=subprocess.run([str(x),str(budget)],input=''.join(record(*ab) for ab in todo[k:k+60]),
                            text=True,capture_output=True,check=True).stdout.splitlines()
        for row in rows:
            i,j,q,n,c,v,*owners=map(int,row.split())
            counts[q]+=1;total+=[n,c,v]
            if q:out.append((i,j,q,owners))
        if k%300==0:print("processed",sum(counts.values()),"0/1/timeout",dict(counts),flush=True)
    print("budget ms",budget,"counts",dict(counts),"nodes/contradictions/row insertions",total.tolist(),
          "elapsed",round(time.monotonic()-t0,2),flush=True)
    print("parity witnesses (not chirotopes)",[(i,j,compact(8,i),compact(9,j),O) for i,j,q,O in out if q==1][:5])
    print("remaining grid profiles",sorted(Counter((max(map(pc,S[8][i][0])),max(map(pc,S[9][j][0])),q)
                                                   for i,j,q,_ in out).items()))
    # Transfer actual skeletons, not opaque or order-dependent catalog IDs.
    import json,zlib,base64
    ids=[sorted({row[k] for row in out}) for k in (0,1)]
    D=[[compact(k+8,i) for i in ids[k]] for k in (0,1)]
    D.append([(ids[0].index(i),ids[1].index(j),q) for i,j,q,_ in out])
    payload=zlib.compress(json.dumps(D,separators=(',',':')).encode(),9)
    print("remaining catalog zlib/base64",len(payload),base64.b64encode(payload).decode(),flush=True)
```
