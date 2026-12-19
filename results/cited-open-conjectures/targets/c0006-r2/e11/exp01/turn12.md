```python
from itertools import combinations
from collections import defaultdict, Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess, shutil, hashlib
import numpy as np

def longest(b):
    h,n,_=b.shape
    L=np.ones((h,n),np.int8); Q=L.copy()
    for d in range(1,n):
        i=np.arange(n-d); j=i+d
        l=b[:,i,j]*(1+Q[:,j]); q=b[:,i,j]*(1+L[:,i])
        L[:,i]=np.maximum(L[:,i],l); Q[:,j]=np.maximum(Q[:,j],q)
    return L.max(axis=1)

W=np.array([sum(1<<i for i in c) for c in combinations(range(16),8)
            if all(t<=2*j for j,t in enumerate(c))])
B=np.zeros((len(W),17,17),bool)
for i,j in combinations(range(1,17),2):
    B[:,i,j]=B[:,j,i]=~(((W>>(i-1))&1).astype(bool) & ~((W>>(j-1))&1).astype(bool))
branches=[]
for a in range(17):
    O=(np.arange(17)+a)%17; b=B[:,O][:,:,O]
    ix=np.flatnonzero(longest(b)<9); b=b[ix]; states=[[] for _ in ix]
    for g in range(18):
        h=int(O[(g-1)%17]); old=np.arange(17)+(np.arange(17)>=g)
        t=np.zeros((len(ix),18,18),bool); t[:,old[:,None],old]=b
        for side in (0,1):
            allowed=(O!=0)&((O<=h) if side==0 else (O>h))
            t[:,g,old]=t[:,old,g]=~allowed
            for k in np.flatnonzero(longest(t)<9): states[k].append((g,side))
    branches.extend((int(W[k]),a,s) for k,s in zip(ix,states))
branches.sort(key=lambda t:(len(t[2]),t[1],t[0]))
assert (len(branches),sum(len(s) for _,_,s in branches))==(354,3375)
pending=[151,152,153,154,155,156,157,158,159,161,162,163,164,165,171,173,174,179,180,181,182,183,184,185,186,187,189,190,191,192,193,198,199,201,338,339,340,341,342,343,344]
cases={0:[7,6,5,4,3,2],1:[21,22,23,24,25,26,27],16:[9,8,7]}

# Fixed physical placements allow much stronger degree lower bounds:
# pair vertices whose common-neighbour arc limits the sum of their
# degrees. Savings over their separate degree caps add on disjoint pairs.
src=r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
constexpr int N=28;
constexpr U all=(1u<<N)-1;
U bit(int i){return 1u<<i;}
U low(int i){return bit(i)-1;}
int pc(U x){return __builtin_popcount(x);}
int fst(U x){return __builtin_ctz(x);}
void put(U *A,int i,int j){A[i]|=bit(j);A[j]|=bit(i);}
struct Board{U R[N]{},B[N]{},no[N]{};}; // no[i]: diagonal arrow i->j forbidden
int idx,w,a,v,vi,seq[N],side[N],cap[N],base[17];
vector<int> options[18];
U never[N];
long long generated,pruned,leaves,unresolved,edgevis,lim,raw,allraw;
int localnodes;
bool witness=false,stopped=false,screenonly=false;
auto start=chrono::steady_clock::now();
bool timeout(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>227;}

void ban(Board &b,int i,int j){b.no[i]|=bit(j);}
bool blue(Board &b,int i,U m,bool &ch){
    if(m&b.R[i])return false;
    m&=~b.B[i]; if(m)ch=true;
    b.B[i]|=m;
    while(m){int j=fst(m);m&=m-1;b.B[j]|=bit(i);}
    return true;
}
// Detect support by joining outside and inside alternating paths.
// In the possible-blue graph a negative test proves a normalized
// edge blue. In the forced-blue graph a positive test forces red.
bool paths(Board &b,bool possible,bool &ch){
    U M[N];for(int i=0;i<N;i++)M[i]=possible?(all&~(b.R[i]|bit(i))):b.B[i];
    int il[N][N],iq[N][N],l[N]{},q[N]{};
    for(int d=1;d<N;d++)for(int i=0,j=d;j<N;i++,j++){
        il[i][j]=1+q[j];iq[i][j]=1+l[i];
        if(M[i]&bit(j)){l[i]=max(l[i],il[i][j]);q[j]=max(q[j],iq[i][j]);}
    }
    fill(l,l+N,-99);fill(q,q+N,0);
    for(int d=N-1;d>0;d--)for(int i=0,j=d;j<N;i++,j++){
        int ol=q[i],oq=l[j];
        bool hit=max(ol+il[i][j],oq+iq[i][j])>=8;
        if(possible&&!hit){
            if(!blue(b,i,bit(j),ch))return false;
        }
        if(!possible&&hit){
            if(b.B[i]&bit(j))return false;
            if(!(b.R[i]&bit(j))){put(b.R,i,j);ch=true;}
        }
        if(M[i]&bit(j)){l[j]=max(l[j],ol+1);q[i]=max(q[i],oq+1);}
    }
    return true;
}
// Count the first seven extremal removals in a superset of the
// blue graph. Each round is inclusion-monotone on the survivors.
int peelmax(Board &b,bool outer){
    U S[N];for(int i=0;i<N;i++)S[i]=all&~(b.R[i]|bit(i));
    int cnt=0;
    for(int h=0;h<7;h++)for(int i=0;i<N;i++){
        U z=S[i]&((h%2)?(~low(i+1)):low(i));
        if(!z)continue;
        int j=(bool(h%2)==outer)?31-__builtin_clz(z):fst(z);
        S[i]&=~bit(j);S[j]&=~bit(i);cnt++;
    }
    return cnt;
}
bool prop(Board &b){
    for(;;){
        bool ch=false;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
            U in=low(j)&~low(i+1),out=all&~(in|bit(i)|bit(j));
            U c=b.R[i]&b.R[j];
            if(c&in)ban(b,i,j);
            if(c&out)ban(b,j,i);
            bool no1=b.no[i]&bit(j),no2=b.no[j]&bit(i);
            if(no1&&no2)return false;
            U bad=no1?out:no2?in:0;
            if(bad&&(!blue(b,i,b.R[j]&bad,ch)||!blue(b,j,b.R[i]&bad,ch)))return false;
        }
        if(!paths(b,false,ch)||!paths(b,true,ch))return false;
        int ub[N],sum=0; U poss[N],unk[N];
        for(int i=0;i<N;i++){
            poss[i]=all&~(b.B[i]|bit(i));unk[i]=poss[i]&~b.R[i];
            U out=0,in=0;
            for(U t=poss[i];t;t&=t-1){
                int j=fst(t);
                if(!(b.no[i]&bit(j)))out|=bit(j);
                if(!(b.no[j]&bit(i)))in|=bit(j);
            }
            int ro=pc(b.R[i]&~in),ri=pc(b.R[i]&~out),rd=pc(b.R[i]);
            if(ro>8||ri>8||rd>cap[i])return false;
            if(ro==8&&!blue(b,i,unk[i]&~in,ch))return false;
            if(ri==8&&!blue(b,i,unk[i]&~out,ch))return false;
            if(rd==cap[i]&&!blue(b,i,unk[i],ch))return false;
            ub[i]=min({cap[i],pc(poss[i]),min(8,pc(out))+min(8,pc(in))});
            sum+=ub[i];
        }
        int want=2*(378-min(peelmax(b,false),peelmax(b,true)));
        assert(want>=420);
        if(sum<want)return false;
        // An edge between i,j contributes twice. The other neighbours
        // contribute their union once and their allowed overlap once.
        U bins[34][N]{};int mx=0;
        for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
            U rest=all&~(bit(i)|bit(j)),both=poss[i]&poss[j];
            U in=low(j)&~low(i+1);
            int overlap=max((b.no[i]&bit(j))?0:pc(both&rest&~in),
                            (b.no[j]&bit(i))?0:pc(both&in));
            int bound=pc((poss[i]|poss[j])&rest)+overlap+2*bool(poss[i]&bit(j));
            int gain=ub[i]+ub[j]-bound;
            if(gain>0){assert(gain<34);bins[gain][i]|=bit(j);mx=max(mx,gain);}
        }
        U used=0;int savings=0,charge[N]{};
        for(int g=mx;g>0;g--)for(int i=0;i<N;i++)if(!(used&bit(i))){
            U t=bins[g][i]&~used;
            if(t){int j=fst(t);used|=bit(i)|bit(j);savings+=g;
                charge[i]=charge[j]=g;}
        }
        if(sum-savings<want)return false;
        for(int i=0;i<N;i++){
            // Exclude the pair containing i from the other-vertex bound.
            int lb=want-(sum-ub[i]-(savings-charge[i]));
            if(lb>pc(poss[i]))return false;
            if(lb==pc(poss[i])&&unk[i]){
                ch=true;
                for(U t=unk[i];t;t&=t-1){
                    int j=fst(t);
                    if(b.B[i]&bit(j))return false;
                    put(b.R,i,j);
                }
            }
        }
        if(!ch)return true;
    }
}
int search(Board b,bool root){
    if(!root && ++localnodes>lim)return -1;
    edgevis++;
    if(!prop(b))return 0;
    if(root)leaves++;
    int x=-1,y=-1,best=-1;
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(!((b.B[i]|b.R[i])&bit(j))){
        int sc=pc(b.R[i])*pc(b.R[j])+2*pc(b.B[i]|b.B[j]);
        if(sc>best){best=sc;x=i;y=j;}
    }
    if(x<0){
        cout<<"W";
        for(int i=0;i<N;i++)cout<<" "<<hex<<(b.R[i]>>(i+1))<<dec;
        cout<<endl;witness=true;return 1;
    }
    Board c=b;put(c.R,x,y);int t=search(c,false);
    if(t)return t;
    put(b.B,x,y);return search(b,false);
}
void finish(){
    raw++;
    if(((raw&127)==0)&&timeout()){stopped=true;return;}
    Board b;memcpy(b.B,never,sizeof never);
    int h=-1;
    for(int i=0;i<N;i++){
        if(seq[i]>=0){h=seq[i];continue;}
        int pred=h<0?(a+16)%17:h;
        bool s=side[i];
        for(int j=0;j<N;j++)if(seq[j]>=0){
            int id=seq[j];
            if(!id||!(s?id>pred:id<=pred))put(b.B,i,j);
        }
        if(s)ban(b,i,v);else ban(b,v,i);
    }
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)if(seq[i]>=0&&seq[j]>=0){
        int u=min(seq[i],seq[j]),t=max(seq[i],seq[j]);
        int p=seq[i]==u?i:j, q=i+j-p;
        if(!u){
            if(b.B[i]&bit(j))return;
            put(b.R,i,j);
            if(w&bit(t-1))ban(b,q,p);else ban(b,p,q);
        }else{
            ban(b,q,p); // common neighbour v is on arc from t to u
            if(!(w&bit(u-1))||(w&bit(t-1)))put(b.B,i,j);
        }
    }
    generated++;
    localnodes=0;
    int res=search(b,true);
    if(res<0)unresolved++;
    if(!res)pruned++;
}
void gen(int p,int g){
    if(stopped||witness)return;
    if(p==N){if(g==17)finish();return;}
    if(p==v){
        if(g==vi){seq[p]=0;gen(p+1,g+1);}
        return;
    }
    if(g<17&&g!=vi&&(p>v||g<vi)){
        seq[p]=base[g];gen(p+1,g+1);
    }
    if(p-g<11 && (p>v||v-p-1>=vi-g))
        for(int s:options[g]){seq[p]=-1;side[p]=s;gen(p+1,g);}
}
int main(){
    for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
        bool ok=false;
        for(int h=0;h<=7;h++)
            if(i>=(h+1)/2 && N-1-j>=h/2 && j-i-1>=7-h)ok=true;
        if(!ok)put(never,i,j);
    }
    int t;while(cin>>idx>>w>>a>>v>>t>>lim){
        if(timeout())break;
        --v;vi=(17-a)%17;
        for(int i=0;i<17;i++)base[i]=(i+a)%17;
        for(auto &z:options)z.clear();
        while(t--){int g,s;cin>>g>>s;options[g].push_back(s);}
        for(int i=0;i<N;i++)cap[i]=i==27?14:16-(i<v);
        raw=generated=pruned=leaves=unresolved=edgevis=0;stopped=false;
        gen(0,0);
        cout<<"P "<<idx<<" "<<a<<" "<<v+1<<" "<<stopped<<" "<<raw<<" "
            <<generated<<" "<<leaves<<" "<<unresolved<<" "<<edgevis<<endl;
        if(stopped||witness)break;
    }
}
'''
# Start with the maximum and minimum source-to-sink density in each cut;
# alternate cuts. A record is complete only if the placement loop finishes
# AND all residual two-colour subtrees are exhausted.
def allowed(w):
    return sum(bool(w>>i&1) and not(w>>j&1) for i,j in combinations(range(16),2))
gs=defaultdict(list)
for ix in pending:
    w,a,st=branches[ix]
    gs[a].append((allowed(w),ix))
schedule=[]
for ci in range(7):
    for k in range(17):
        for a in (1,0,16):
            if k>=len(gs[a]) or ci>=len(cases[a]): continue
            g=sorted(gs[a]); ix=g[k//2 if k%2==0 else -1-k//2][1] if False else (
                g[k//2][1] if k%2==0 else g[-1-k//2][1])
            v=cases[a][ci]
            w,_,st=branches[ix]
            schedule.append((ix,w,a,v,st))
with TemporaryDirectory(prefix="anchored-pair-bound-") as tmp:
    path=Path(tmp)
    (path/"p.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(path/"p.cpp"),"-o",str(path/"p")],check=True)
    inp="".join(f"{ix} {w} {a} {v} {len(st)} 45 "+
                " ".join(f"{g} {s}" for g,s in st)+"\n" for ix,w,a,v,st in schedule)
    start=monotonic()
    p=subprocess.run([str(path/"p")],input=inp,text=True,capture_output=True,timeout=245)
    if p.stderr: print(p.stderr[-2000:])
    result=[]
    for line in p.stdout.splitlines():
        if line.startswith("W"):
            print(line)
            masks=[int(z,16) for z in line.split()[1:]]
            R=np.zeros((28,28),np.int64)
            for i,j in combinations(range(28),2): R[i,j]=masks[i]>>(j-i-1)&1
            b=np.triu(1-R,1); L=b.copy(); Q=b.copy()
            for m in range(3,10):
                ll=np.zeros_like(L); qq=np.zeros_like(Q)
                for i,j in combinations(range(28),2):
                    ll[i,j]=b[i,j]*Q[i+1:j,j].sum()
                    qq[i,j]=b[i,j]*L[i,i+1:j].sum()
                L,Q=ll,qq
            cnt=int((R*(R@R@R)).sum()),int(L.sum())
            print("MC4/AP9, red edges",cnt,int(R.sum()))
            assert cnt==(0,0)
        elif line.startswith("P "): result.append(tuple(map(int,line.split()[1:])))
    print("seconds,scheduled,recorded",round(monotonic()-start,1),len(schedule),len(result))
    print("record format: index,cut,anchor,interrupted,raw placements,geometry-pass,"
          "propagation-pass,colour-budget-unknown,search nodes")
    print("first records",result[:18])
    print("exhausted word/anchor pairs",[(r[0],r[2]) for r in result if not r[3] and not r[7]])
    print("nonzero residual counts",[(r[0],r[2],r[7]) for r in result if r[7]][:60])
    print("totals raw,geometry-pass,propagation-pass,unknown,nodes",
          [sum(r[i] for r in result) for i in range(4,9)])
    print("record digest",hashlib.sha256(repr(result).encode()).hexdigest())
    p.check_returncode()
```
