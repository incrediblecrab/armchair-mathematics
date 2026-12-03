```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import hashlib
import shutil
import subprocess
import numpy as np

# Rebuild the 354 branches without relying on a previous run's files.
def longest(B):
    m, n, _ = B.shape
    L = np.ones((m, n), dtype=np.int8)
    Q = L.copy()
    for d in range(1, n):
        i = np.arange(n-d)
        j = i+d
        l = B[:, i, j]*(1+Q[:, j])
        q = B[:, i, j]*(1+L[:, i])
        L[:, i] = np.maximum(L[:, i], l)
        Q[:, j] = np.maximum(Q[:, j], q)
    return L.max(axis=1)

W = np.array([sum(1 << i for i in c) for c in combinations(range(16), 8)
              if all(t <= 2*j for j, t in enumerate(c))])
assert len(W) == 1430
B = np.zeros((len(W), 17, 17), dtype=bool)
for i, j in combinations(range(1, 17), 2):
    B[:, i, j] = B[:, j, i] = ~(((W >> (i-1)) & 1).astype(bool) &
                                   ~((W >> (j-1)) & 1).astype(bool))
branches = []
for a in range(17):
    O = (np.arange(17)+a) % 17
    b = B[:, O][:, :, O]
    ix = np.flatnonzero(longest(b) < 9)
    b = b[ix]
    st = [[] for _ in ix]
    for g in range(18):
        h = int(O[(g-1) % 17])
        old = np.arange(17)+(np.arange(17) >= g)
        t = np.zeros((len(ix), 18, 18), dtype=bool)
        t[:, old[:, None], old] = b
        for s in (0, 1):
            ok = (O != 0) & ((O <= h) if s == 0 else (O > h))
            t[:, g, old] = t[:, old, g] = ~ok
            mask = sum(1 << int(i) for i in O[ok])
            for k in np.flatnonzero(longest(t) < 9):
                st[k].append((g, mask))
    branches.extend((int(W[k]), a, v) for k, v in zip(ix, st))
branches.sort(key=lambda t: (len(t[2]), t[1], t[0]))
assert (len(branches), sum(len(x[2]) for x in branches)) == (354, 3375)

# Exact fixed-order search. At each node, both colour implications are
# derived from the actual forbidden copies. A limit returns UNKNOWN.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
using U=uint32_t;
U bit(int i){return U(1)<<i;}
U low(int i){return bit(i)-1;}
int pc(U x){return __builtin_popcount(x);}
int first(U x){return __builtin_ctz(x);}
struct Board {
    int n=0,v=0,id[28]{};
    U R[28]{},B[28]{};
};
struct Opt{int g;U mask;};
int word, a, capgap[18], caprest[19], futurecap[18];
U futuremask[18];
vector<Opt> opts;
long long visits,fulls,decisions,gapwork;
const long long limit=24000;
const auto beginclock=chrono::steady_clock::now();
bool timeout(){return chrono::duration<double>(chrono::steady_clock::now()-beginclock).count()>234;}
void put(U *A,int i,int j){A[i]|=bit(j);A[j]|=bit(i);}
Board insertx(const Board &b,Opt st){
    Board c;
    int p=st.g+b.n-17;
    c.n=b.n+1;
    c.v=b.v+(p<=b.v);
    for(int i=0;i<b.n;i++){
        int j=i+(i>=p);
        c.id[j]=b.id[i];
        auto shift=[&](U x){return (x&low(p))|((x&~low(p))<<1);};
        c.R[j]=shift(b.R[i]);c.B[j]=shift(b.B[i]);
    }
    c.id[p]=-1;
    for(int j=0;j<c.n;j++)
        if(c.id[j]>=0 && !(st.mask&bit(c.id[j]))) put(c.B,p,j);
    return c;
}

// A hypothetical blue edge has an inward continuation and an outward
// prefix. Only the latter is required to start at a left endpoint.
bool copies(Board &b,bool &changed){
    const int n=b.n;
    U all=low(n);
    auto blue=[&](int i,U m){
        if(m&b.R[i])return false;
        m&=~b.B[i];
        if(m){changed=true;b.B[i]|=m;}
        while(m){int j=first(m);m&=m-1;b.B[j]|=bit(i);}
        return true;
    };
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        U c=b.R[i]&b.R[j];
        if(!c)continue;
        U in=low(j)&~low(i+1),out=all&~(in|bit(i)|bit(j));
        if((c&in)&&(c&out))return false;
        U ban=(c&in)?out:in;
        if(!blue(i,b.R[j]&ban)||!blue(j,b.R[i]&ban))return false;
    }
    int il[28][28],iq[28][28],l[28]{},q[28]{};
    for(int d=1;d<n;d++)for(int i=0,j=d;j<n;i++,j++){
        il[i][j]=1+q[j];iq[i][j]=1+l[i];
        if(b.B[i]&bit(j)){
            l[i]=max(l[i],il[i][j]);q[j]=max(q[j],iq[i][j]);
        }
    }
    fill(l,l+n,-99);fill(q,q+n,0);
    for(int d=n-1;d>0;d--)for(int i=0,j=d;j<n;i++,j++){
        int ol=q[i],oq=l[j];
        bool needed=max(ol+il[i][j],oq+iq[i][j])>=8;
        if(b.B[i]&bit(j)){
            if(needed)return false;
            l[j]=max(l[j],ol+1);q[i]=max(q[i],oq+1);
        }else if(needed && !(b.R[i]&bit(j))){
            put(b.R,i,j);changed=true;
        }
    }
    return true;
}
bool prop(Board &b,bool density,int g){
    const int n=b.n,rem=28-n;
    U all=low(n);
    for(;;){
        bool change=false;
        if(!copies(b,change))return false;
        int usum=0,raw[28],upper[28];
        for(int i=0;i<n;i++){
            int cap=16-(i<b.v),rd=pc(b.R[i]);
            if(rd>cap)return false;
            U unk=all&~(b.R[i]|b.B[i]|bit(i));
            if(rd==cap && unk){
                change=true;
                while(unk){int j=first(unk);unk&=unk-1;put(b.B,i,j);}
            }
        }
        if(density){
            usum=rem*futurecap[g];
            for(int i=0;i<n;i++){
                bool can=b.id[i]<0 || (futuremask[g]&bit(b.id[i]));
                raw[i]=n-1-pc(b.B[i])+(can?rem:0);
                upper[i]=min(raw[i],16-(i<b.v));
                usum+=upper[i];
            }
            if(usum<420)return false;
            if(usum==420)for(int i=0;i<n;i++)if(upper[i]==raw[i]){
                U m=all&~(b.R[i]|b.B[i]|bit(i));
                if(m)change=true;
                while(m){int j=first(m);m&=m-1;put(b.R,i,j);}
            }
            if(n==28){
                // From the all-permitted-red graph one must delete at
                // least raw[i]-cap[i] edges incident to each vertex i.
                // For a subset H only unknown internal edges of H can
                // be charged twice in this sum.
                int poss=0,gain=0,weight[28];
                for(int i=0;i<n;i++){
                    poss+=raw[i];weight[i]=raw[i]-(16-(i<b.v));
                }
                poss/=2;
                for(;;){
                    int i=int(max_element(weight,weight+n)-weight);
                    if(weight[i]<=0)break;
                    gain+=weight[i];weight[i]=-100;
                    if(poss-gain<210)return false;
                    U m=all&~(b.R[i]|b.B[i]|bit(i));
                    while(m){int j=first(m);m&=m-1;--weight[j];}
                }
            }
        }
        if(!change)return true;
    }
}

// Independently compare the fast copy-only closure against literal
// subset enumeration on random partial colourings before using it.
bool direct(Board &b){
    int n=b.n;
    for(;;){
        bool ch=false;
        for(U m=0;m<bit(n);m++){
            int k=pc(m);
            if(k!=4&&k!=9)continue;
            int v[9],z=0;
            for(U t=m;t;t&=t-1)v[z++]=first(t);
            const int ar[]={0,1,2,3,0}, ab[]={0,8,1,7,2,6,3,5,4};
            auto p=k==4?ar:ab;
            auto same=k==4?b.R:b.B,opp=k==4?b.B:b.R;
            int un=0,x=0,y=0;
            for(int t=0;t<(k==4?4:8);t++){
                int i=v[p[t]],j=v[p[t+1]];
                if(opp[i]&bit(j)){un=2;break;}
                if(!(same[i]&bit(j))){++un;x=i;y=j;}
            }
            if(!un)return false;
            if(un==1){put(opp,x,y);ch=true;}
        }
        if(!ch)return true;
    }
}
void selftest(){
    mt19937 gen(74139);
    for(int t=0;t<1200;t++){
        Board b;b.n=9+t%4;
        int rr=t%4==0?0:1+t%3,bb=2+t%6;
        for(int i=0;i<b.n;i++)for(int j=i+1;j<b.n;j++){
            int s=gen()%12;
            if(s<rr)put(b.R,i,j);
            else if(s<rr+bb)put(b.B,i,j);
        }
        Board c=b;
        bool v=direct(b),w=true,ch;
        do{ch=false;w=copies(c,ch);}while(w&&ch);
        assert(v==w);
        if(w)for(int i=0;i<b.n;i++)assert(b.B[i]==c.B[i]&&b.R[i]==c.R[i]);
    }
}
// Maximum size of an isolated gap, allowing both arc choices at each
// visit if both passed the 18-vertex test. Other gaps are NOT charged
// to this bound; it uses only hereditary copy and degree-cap pruning.
void gapdfs(const Board &b,int g){
    int m=b.n-17;
    capgap[g]=max(capgap[g],m);
    if(capgap[g]==11)return;
    for(auto op:opts)if(op.g==g){
        ++gapwork;
        Board c=insertx(b,op);
        if(prop(c,false,0))gapdfs(c,g);
        if(capgap[g]==11)return;
    }
}
int search(Board b,int g,int used){
    if(++visits>limit || ((visits&255)==0&&timeout()))return -1;
    if(28-b.n>caprest[g]-used)return 0;
    if(!prop(b,true,g))return 0;
    if(b.n<28){
        for(auto op:opts)if(op.g>=g){
            int u=op.g==g?used+1:1;
            if(u>capgap[op.g] || 28-b.n-1>caprest[op.g]-u)continue;
            int ans=search(insertx(b,op),op.g,u);
            if(ans)return ans;
        }
        return 0;
    }
    int x=-1,y=-1,best=-1;
    for(int i=0;i<28;i++)for(int j=i+1;j<28;j++)
        if(!((b.R[i]|b.B[i])&bit(j))){
            int sc=pc(b.R[i])*pc(b.R[j])+2*pc(b.B[i]|b.B[j]);
            if(sc>best){best=sc;x=i;y=j;}
        }
    if(x<0){
        cout<<"WITNESS "<<word<<" "<<a;
        for(int i=0;i<28;i++)cout<<" "<<hex<<(b.R[i]>>(i+1))<<dec;
        cout<<endl;
        return 1;
    }
    decisions++;
    Board c=b;put(c.R,x,y);
    int ans=search(c,g,used);
    if(ans)return ans;
    put(b.B,x,y);
    return search(b,g,used);
}
int main(){
    selftest();
    cout<<"SELFTEST 1200"<<endl;
    int idx=0,k;
    while(cin>>word>>a>>k){
        opts.clear();
        for(int i=0;i<k;i++){Opt u;cin>>u.g>>u.mask;opts.push_back(u);}
        if(timeout())break;
        Board b;b.n=17;b.v=(17-a)%17;
        for(int i=0;i<17;i++)b.id[i]=(a+i)%17;
        for(int i=0;i<17;i++)for(int j=i+1;j<17;j++){
            int u=min(b.id[i],b.id[j]),v=max(b.id[i],b.id[j]);
            if(!u)put(b.R,i,j);
            else if(!(word&bit(u-1))||(word&bit(v-1)))put(b.B,i,j);
        }
        fill(capgap,capgap+18,0);gapwork=0;
        bool ok=prop(b,false,0);
        if(ok)for(int g=0;g<18;g++)gapdfs(b,g);
        caprest[18]=0;
        for(int g=17;g>=0;g--){
            caprest[g]=caprest[g+1]+capgap[g];
            futuremask[g]=0;futurecap[g]=0;
            for(auto op:opts)if(op.g>=g && capgap[op.g]){
                futuremask[g]|=op.mask;
                futurecap[g]=max(futurecap[g],min(16-(op.g<=b.v),10+pc(op.mask)));
            }
        }
        visits=decisions=0;
        int ans=ok?search(b,0,0):0;
        cout<<"BR "<<idx++<<" "<<word<<" "<<a<<" "<<ans<<" "
            <<visits<<" "<<decisions<<" "<<gapwork<<" "<<caprest[0]<<endl;
        if(ans==1)break;
    }
}
'''
with TemporaryDirectory(prefix="anchor-search-") as tmp:
    path = Path(tmp)
    (path/"search.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    if not cc:
        raise RuntimeError("C++ compiler unavailable")
    subprocess.run([cc, "-O3", "-std=c++17", str(path/"search.cpp"), "-o", str(path/"search")],
                   check=True)
    stdin = "".join(f"{w} {a} {len(st)} " + " ".join(f"{g} {m}" for g,m in st) + "\n"
                    for w,a,st in branches)
    t0 = monotonic()
    p = subprocess.run([str(path/"search")], input=stdin, text=True, capture_output=True,
                       timeout=251)
    print("returncode", p.returncode, "seconds", round(monotonic()-t0, 2), flush=True)
    if p.stderr:
        print(p.stderr[-2500:], flush=True)
    rows = []
    for line in p.stdout.splitlines():
        if line.startswith("BR "):
            rows.append(tuple(map(int, line.split()[1:])))
        elif line.startswith("WITNESS "):
            print(line)
            masks = [int(x,16) for x in line.split()[3:]]
            assert len(masks)==28
            R = np.zeros((28,28), dtype=np.int64)
            for i,j in combinations(range(28),2):
                R[i,j] = (masks[i] >> (j-i-1)) & 1
            blue = np.triu(1-R,1)
            L = blue.copy()
            Q = L.copy()
            for m in range(3,10):
                ll = np.zeros_like(L)
                qq = np.zeros_like(Q)
                for i,j in combinations(range(28),2):
                    ll[i,j] = blue[i,j]*Q[i+1:j,j].sum()
                    qq[i,j] = blue[i,j]*L[i,i+1:j].sum()
                L,Q = ll,qq
            counts = int((R*(R@R@R)).sum()),int(L.sum())
            print("MC4, AP9, red edges:", counts, int(R.sum()))
            assert counts==(0,0)
        else:
            print(line)
    print("completed branch records", len(rows), "statuses (-1=UNKNOWN,0=exhausted,1=witness)",
          dict(Counter(r[3] for r in rows)))
    print("unresolved indices", [r[0] for r in rows if r[3]==-1],
          "untested indices", (len(rows),353) if len(rows)<354 else [])
    print("totals: placement/colour nodes, edge decisions, isolated-gap nodes",
          [sum(r[j] for r in rows) for j in (4,5,6)])
    print("isolated-gap capacity sum histogram", sorted(Counter(r[7] for r in rows).items()))
    print("hardest exhausted records [index,word,first,status,nodes,decisions,gapnodes,capacity]",
          sorted((r for r in rows if r[3]==0), key=lambda r:-r[4])[:12])
    print("records SHA256", hashlib.sha256(
        "".join(" ".join(map(str,r))+"\n" for r in rows).encode()).hexdigest())
    p.check_returncode()
```
