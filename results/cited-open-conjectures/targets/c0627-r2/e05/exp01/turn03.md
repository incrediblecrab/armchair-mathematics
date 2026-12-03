```python
import itertools as it, math, subprocess, tempfile, time
from pathlib import Path
import numpy as np

start = time.monotonic()
D = np.array(list(it.product(range(3), repeat=3)), dtype=np.int16)
pw = np.array([9, 3, 1], dtype=np.int16)
A = D[np.indices((27, 27, 27)).reshape(3, -1).T]
A = A[(A[:, 0] * np.cross(A[:, 1], A[:, 2])).sum(axis=1) % 3 != 0]
act = (((D[None] @ A) % 3) @ pw).astype(np.uint8)
five = np.array(list(it.combinations_with_replacement(range(27), 5)), dtype=np.uint8)
last = ((-1 - D[five].sum(axis=1)) % 3) @ pw
ok = last >= five[:, -1]
six = np.column_stack((five[ok], last[ok]))
rows = np.sort(np.column_stack((np.tile([9, 3, 1], (len(six), 1)), six)), axis=1).astype(np.uint8)
norm = sorted(map(bytes, rows))
seen, K, masses = set(), [], []
for key in norm:
    if key in seen:
        continue
    r = np.frombuffer(key, dtype=np.uint8)
    images = np.sort(act[:, r], axis=1)
    has = np.logical_and.reduce([(images == j).any(axis=1) for j in (9, 3, 1)])
    seen.update(map(bytes, images[has]))
    aut = int((images == r).all(axis=1).sum()) * math.prod(math.factorial(int(n)) for n in np.bincount(r))
    K.append(r)
    masses.append(math.factorial(9) // aut)
assert seen == set(norm) and len(K) == 473 and sum(masses) == 25095280

coarse = np.array(list(it.product(range(3), repeat=9)), dtype=np.int16)
tails = [coarse[coarse.sum(axis=1) == s] for s in range(19)]
p9 = 9 ** np.arange(8, -1, -1, dtype=np.int64)
chunks = []
for B, deficit, expected in ((2, 5, 1782), (3, 14, 634635)):
    E = coarse[3 * coarse.sum(axis=1) <= deficit]
    raw = labeled = nclass = 0
    for i, r in enumerate(K):
        u = D @ D[r].T % 3
        L = 3 * u.sum(axis=1)
        u = u[(L >= 45 - 9*B) & (L <= 45)]
        bad = ~(u[None] <= (2-E)[:, None, :]).all(axis=2).any(axis=1)
        if not bad.any():
            continue
        d = np.concatenate([3*e + tails[deficit - 3*int(e.sum())] for e in E[bad]])
        raw += len(d)
        labeled += masses[i]*len(d)
        cuts = np.r_[0, np.flatnonzero(r[:-1] != r[1:]) + 1, 9]
        for lo, hi in zip(cuts[:-1], cuts[1:]):
            d[:, lo:hi].sort(axis=1)
        keys, counts = np.unique(d @ p9, return_counts=True)
        d = (keys[:, None] // p9) % 9
        images = act[:, r]
        valid = (np.sort(images, axis=1) == r).all(axis=1)
        perms = np.unique(np.argsort(images[valid], axis=1, kind="stable"), axis=0)
        canon = keys.copy()
        for p in perms:
            np.minimum(canon, d @ p9[np.argsort(p)], out=canon)
        reps, inv = np.unique(canon, return_inverse=True)
        weights = np.zeros(len(reps), dtype=np.int64)
        np.add.at(weights, inv, counts)
        assert np.isin(reps, keys).all() and weights.sum() == counts.sum()
        dec = (reps[:, None] // p9) % 9
        chunks.append(np.column_stack((np.full(len(dec), i), np.full(len(dec), B), weights, dec)))
        nclass += len(reps)
    assert raw == expected
    print("B, 3v misses, fully labeled misses, symmetry classes:", B, raw, labeled, nclass, flush=True)
cases = np.concatenate(chunks)
cases = cases[np.argsort(cases[:, 0], kind="stable")]
data = [str(len(K))] + [" ".join(map(str, r)) for r in K] + [str(len(cases))]
data += [" ".join(map(str, row)) for row in cases]

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = uint64_t;
struct Table { U len[2], cap[9][9]; };
static Table t[13][243];
static int ds[27][3], a[13][3], shift5[243][6], add5[243][243], neg5[243];
static vector<array<int,3>> bases;
static vector<array<array<int,3>,13>> coeff;
int det(const int *x,const int *y,const int *z){
    return x[0]*(y[1]*z[2]-y[2]*z[1])+x[1]*(y[2]*z[0]-y[0]*z[2])+x[2]*(y[0]*z[1]-y[1]*z[0]);
}
void init(){
    int n=0;
    for(int i=0;i<27;i++){
        int h=i; for(int j=2;j>=0;j--){ds[i][j]=h%3;h/=3;}
        int f=0;for(int x:ds[i])if(x){f=x;break;}
        if(f==1){copy(ds[i],ds[i]+3,a[n]);n++;}
    }
    assert(n==13);
    for(int i=0;i<243;i++){
        int h=i,s=0;
        for(int j=0;j<5;j++){shift5[i][j]=h%3;h/=3;s+=shift5[i][j];}
        shift5[i][5]=(12-s)%3;
    }
    for(int i=0;i<243;i++)for(int j=0;j<243;j++){
        int k=0;
        for(int g=4;g>=0;g--) k=3*k+(shift5[i][g]+shift5[j][g])%3;
        add5[i][j]=k;
        if(!k)neg5[i]=j;
    }
    for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)for(int k=j+1;k<13;k++){
        if(det(a[i],a[j],a[k])%3==0)continue;
        bases.push_back({i,j,k});
        array<array<int,3>,13> C{};
        for(int g=0;g<13;g++){
            int found=0;
            for(auto &v:ds){
                bool ok=true;
                for(int h=0;h<3;h++) if((v[0]*a[i][h]+v[1]*a[j][h]+v[2]*a[k][h])%3!=a[g][h])ok=false;
                if(ok){copy(v,v+3,C[g].begin());found++;}
            }
            assert(found==1);
        }
        coeff.push_back(C);
    }
}
static int ord[9];
void tables(const array<int,9>&r){
    int W[9][3]={},n=3;
    for(int j=0;j<3;j++){
        ord[j]=find(r.begin(),r.end(),ds[0][0]+(j==0?9:j==1?3:1))-r.begin();
        assert(ord[j]<9);W[j][j]=1;
    }
    for(int h=0;h<9;h++)if(h!=ord[0]&&h!=ord[1]&&h!=ord[2])ord[n++]=h;
    for(int h=3;h<8;h++)copy(ds[r[ord[h]]],ds[r[ord[h]]]+3,W[h]);
    for(int j=0;j<3;j++){
        int s=0;for(int h=0;h<8;h++)s+=W[h][j];
        W[8][j]=(18-s)%9;
        assert(W[8][j]%3==ds[r[ord[8]]][j]);
    }
    for(int g=0;g<13;g++){
        int base[27][9]={};
        for(int v=0;v<27;v++)for(int h=0;h<9;h++){
            int s=0;for(int j=0;j<3;j++)s+=W[h][j]*(a[g][j]+3*ds[v][j]);
            base[v][h]=s%9;
        }
        for(int y=0;y<243;y++){
            Table &T=t[g][y];T=Table{};
            for(int v=0;v<27;v++){
                int L=0,M=0;U bit=U(1)<<v, nb=bit<<27;
                for(int h=0;h<9;h++){
                    int x=(base[v][h]+(h<3?0:3*shift5[y][h-3]))%9;
                    int m=x?9-x:0;
                    L+=x;M+=m;
                    T.cap[h][x]|=bit;T.cap[h][m]|=nb;
                }
                assert(L%9==0&&M%9==0);
                for(int B=2;B<=3;B++){
                    if(45-9*B<=L&&L<=45)T.len[B-2]|=bit;
                    if(45-9*B<=M&&M<=45)T.len[B-2]|=nb;
                }
            }
            for(int h=0;h<9;h++)for(int c=1;c<9;c++)T.cap[h][c]|=T.cap[h][c-1];
        }
    }
}
struct Stats {long long cases=0,empty=0,join=0,product=0,surv=0,lifts=0,weighted=0,maxprod=0;};
int main(){
    init();
    int nk;assert(scanf("%d",&nk)==1);vector<array<int,9>> K(nk);
    for(auto &r:K)for(int &x:r)assert(scanf("%d",&x)==1);
    int nc;assert(scanf("%d",&nc)==1);
    int prev=-1; Stats st[4];int printed=0;
    for(int it=0;it<nc;it++){
        int i,B,w,d[9],c[9];
        assert(scanf("%d%d%d",&i,&B,&w)==3); for(auto &x:d)assert(scanf("%d",&x)==1);
        if(i!=prev){tables(K[i]);prev=i;}
        for(int h=0;h<9;h++)c[h]=8-d[ord[h]];
        int list[13][243],cnt[13]={};bool bad[13][243];
        int order[9];for(int h=0;h<9;h++)order[h]=h;
        sort(order,order+9,[&](int h,int j){return c[h]<c[j];});
        int ncap=0;while(ncap<9&&c[order[ncap]]<8)ncap++;
        Stats &s=st[B];s.cases++;
        for(int g=0;g<13;g++)for(int y=0;y<243;y++){
            const Table &T=t[g][y];U bits=T.len[B-2];
            for(int j=0;j<ncap && bits;j++){int h=order[j];bits &= T.cap[h][c[h]];}
            bad[g][y]=!bits;if(!bits)list[g][cnt[g]++]=y;
        }
        if(*min_element(cnt,cnt+13)==0){s.empty++;continue;}
        int best=-1,prod=243*243*243+1;
        for(int j=0;j<(int)bases.size();j++){
            auto [l,m,n]=bases[j];int p=cnt[l]*cnt[m]*cnt[n];
            if(p<prod){prod=p;best=j;}
        }
        s.join++;s.product+=prod;s.maxprod=max(s.maxprod,(long long)prod);
        auto [l,m,n]=bases[best];auto &C=coeff[best];
        int checks[10],k=0;
        for(int g=0;g<13;g++)if(g!=l&&g!=m&&g!=n)checks[k++]=g;
        sort(checks,checks+10,[&](int g,int h){return cnt[g]<cnt[h];});
        long long surv=0;
        for(int e=0;e<cnt[l];e++)for(int f=0;f<cnt[m];f++){
            int vl=list[l][e],vm=list[m][f],pl[3]={0,vl,neg5[vl]},pm[3]={0,vm,neg5[vm]};
            int base[10];bool pairOK=true;
            for(int j=0;j<10;j++){
                int g=checks[j];base[j]=add5[pl[C[g][0]]][pm[C[g][1]]];
                if(C[g][2]==0&&!bad[g][base[j]]){pairOK=false;break;}
            }
            if(!pairOK)continue;
            for(int h=0;h<cnt[n];h++){
                int vn=list[n][h],pn[3]={0,vn,neg5[vn]};bool ok=true;
                for(int j=0;j<10;j++){
                    int g=checks[j];
                    if(!bad[g][add5[base[j]][pn[C[g][2]]]]){ok=false;break;}
                }
                if(ok){
                    surv++;
                    if(printed<3){
                        printf("survivor kernel %d B %d deficits",i,B);for(int x:d)printf(" %d",x);
                        printf(" basis %d %d %d shifts %d %d %d\n",l,m,n,vl,vm,vn);printed++;fflush(stdout);
                    }
                }
            }
        }
        if(surv){s.surv++;s.lifts+=surv;s.weighted+=surv*w;}
    }
    for(int B=2;B<=3;B++){
        Stats s=st[B];
        printf("B=%d classes=%lld empty-direction=%lld joined=%lld basis-products=%lld max-product=%lld surviving-classes=%lld surviving-normalized-lifts=%lld deficit-weighted-survivors=%lld\n",
            B,s.cases,s.empty,s.join,s.product,s.maxprod,s.surv,s.lifts,s.weighted);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="egz_nine_") as folder:
    root = Path(folder)
    (root/"scan.cc").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", str(root/"scan.cc"), "-o", str(root/"scan")], check=True)
    subprocess.run([str(root/"scan")], input="\n".join(data)+"\n", text=True, check=True)
print("seconds", round(time.monotonic()-start, 2))
```
