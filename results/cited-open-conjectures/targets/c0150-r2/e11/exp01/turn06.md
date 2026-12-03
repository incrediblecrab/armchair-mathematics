```python
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, prod
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

start = time.monotonic()
N, p = 5469566585, 998244353
D = tuple(prod(1-pow(q, j, p) for j in range(1, 30)) % p for q in (3, 9))
assert D == (470743131, 722709936)

# The last fully grouped interval in output 5 was [596,660), not [596,953).
lo = 660
totals = [3424268167 + 367696252, 9381158207 + 1007326610, 16 + 1]
pending = Counter({(675270920, 120541677): 1})
resolved = 16

src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t; using W=uint64_t;
constexpr U P=998244353, mask20=(1u<<20)-1, mask30=(1u<<30)-1;
constexpr int B=32, NB=953, CAP=16384;
const W counts[]={0,1,14,300,6722,130812,1452935,9809476,41464285,
119458625,302637885,537014838,830821035,1274970432,2351799225ull};
const int rc[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973};
struct Poly { U a[2][30]{}; };
struct Limb { W id; Poly h; };
vector<Limb> cat[15]; vector<U> tile[15];
U L[2][30], fillB[NB]; W numB[NB], buf[NB][CAP];
int low,high; W visited,stored,firstPairs,jointPairs,examined;
vector<W> targets; unsigned char filterA[1<<17];
U power(U a,U n){W r=1;for(;n;n>>=1,a=W(a)*a%P)if(n&1)r=r*a%P;return r;}
Poly mul(const Poly& x,int dx,const Poly& y,int dy){
    Poly v;
    for(int t=0;t<2;t++)for(int k=0;k<=dx+dy;k++){
        W s=0;for(int j=max(0,k-dx);j<=min(k,dy);j++)s+=W(x.a[t][k-j])*y.a[t][j];
        v.a[t][k]=s%P;
    }
    return v;
}
template<class F> void forest(int rem,int cap,int least,int rank,int dg,const Poly& g,W bits,F& f){
    if(!rem){f(g,bits,0,0);return;}
    if(rem>=least && rem<=cap){
        auto& row=cat[rem];
        for(int i=rem==least?rank:0;i<int(row.size());i++)
            f(mul(g,dg,row[i].h,rem),(bits<<(2*rem))|row[i].id,rem,i);
    }
    for(int j=least;j<=min(cap,rem/2);j++){
        auto& row=cat[j];
        for(int i=j==least?rank:0;i<int(row.size());i++)
            forest(rem-j,cap,j,i,dg+j,mul(g,dg,row[i].h,j),(bits<<(2*j))|row[i].id,f);
    }
}
void init(){
    Poly one;one.a[0][0]=one.a[1][0]=1;
    for(int t=0;t<2;t++){
        U d=1;
        for(int k=1;k<=29;k++){
            U v=(P+1-power(t?9:3,k))%P;assert(v);
            d=W(d)*v%P;L[t][k]=power(v,P-2);
        }
        assert(d==(t?722709936u:470743131u));
    }
    for(int n=1;n<=14;n++){
        auto add=[&](const Poly& g,W bits,int,int){
            Limb tree{bits<<1,{}};
            for(int t=0;t<2;t++){
                W s=0;for(int k=0;k<n;k++){
                    U x=g.a[t][k];s+=W(x)*L[t][1+k];tree.h.a[t][1+k]=x?P-x:0;
                }
                tree.h.a[t][0]=s%P;
            }
            cat[n].push_back(tree);
        };
        forest(n-1,n-1,1,0,0,one,1,add);
        auto& row=cat[n];assert(int(row.size())==rc[n]);
        sort(row.begin(),row.end(),[](auto& a,auto& b){return a.id<b.id;});
        tile[n].resize(((row.size()+B-1)/B)*2*(n+1)*B);
        for(size_t i=0;i<row.size();i++){
            assert(!i || row[i-1].id<row[i].id);
            for(int t=0;t<2;t++)for(int k=0;k<=n;k++)
                tile[n][(((i/B)*2+t)*(n+1)+k)*B+i%B]=row[i].h.a[t][k];
        }
    }
}
string name(int b){return "bucket-"+to_string(b);}
void flush(int b){
    int n=fillB[b];if(!n)return;
    FILE* f=fopen(name(b).c_str(),"ab");assert(f);
    assert(fwrite(buf[b],sizeof(W),n,f)==size_t(n));assert(!fclose(f));
    numB[b]+=n;fillB[b]=0;
}
inline bool maybe(U a){U v=a&mask20;return filterA[v>>3]&(1u<<(v&7));}
template<int M> inline void dot(const U* h,const U* weights,W* s){
    fill_n(s,B,0);for(int k=0;k<=M;k++)for(int j=0;j<B;j++)s[j]+=W(weights[k])*h[k*B+j];
}
template<int M> void enumerate(){
    constexpr int R=28-M;
    auto& row=cat[M];auto& h=tile[M];
    Poly one;one.a[0][0]=one.a[1][0]=1;
    auto visit=[&](const Poly& g,W bits,int last,int rank){
        int from=last==M?rank:0,end=row.size();
        U w[2][M+1];
        for(int t=0;t<2;t++)for(int k=0;k<=M;k++){
            W x=0,y=0;
            for(int j=0;j<=min(R,15);j++)x+=W(g.a[t][j])*L[t][1+k+j];
            for(int j=16;j<=R;j++)y+=W(g.a[t][j])*L[t][1+k+j];
            w[t][k]=(x%P+y%P)%P;
        }
        for(int blk=from/B;blk<=(end-1)/B;blk++){
            int left=max(0,from-blk*B),right=min(B,end-blk*B);
            const U* hp=&h[size_t(blk)*2*(M+1)*B];
            W s[B],v[B];dot<M>(hp,w[0],s);
            bool useful=false;
            for(int j=left;j<right;j++){
                s[j]%=P;int b=s[j]>>20;
                useful|=(low<=b && b<high) || maybe(s[j]);
            }
            W idx0=visited+blk*B+left-from,idx1=idx0+right-left;
            bool sample=idx0==0 || (idx0<=99999999 && 99999999<idx1);
            if(!useful && !sample)continue;
            dot<M>(hp+(M+1)*B,w[1],v);
            for(int j=left;j<right;j++){
                U a=s[j],b=v[j]%P;int bucket=a>>20;W key=(W(a)<<30)|b;
                if(bucket>=low && bucket<high){
                    buf[bucket][fillB[bucket]++]=key;if(fillB[bucket]==CAP)flush(bucket);
                    stored++;
                }
                W idx=idx0+j-left;
                if((sample && (idx==0 || idx==99999999)) ||
                   (maybe(a) && binary_search(targets.begin(),targets.end(),key))){
                    W id=(((bits<<(2*M))|row[blk*B+j].id)<<1);
                    if(idx==0)assert(id==240191980126426452ull && a==862083251 && b==179102963);
                    if(idx==99999999)assert(id==245927248728087936ull && a==932251714 && b==150154748);
                    if(binary_search(targets.begin(),targets.end(),key))
                        printf("HIT %u %u %llu %llu\n",a,b,(unsigned long long)idx,(unsigned long long)id);
                }
            }
        }
        visited+=end-from;
    };
    W prev=visited;forest(R,M,1,0,0,one,1,visit);assert(visited-prev==counts[M]);
}
void group(int bucket){
    size_t n=numB[bucket];if(!n)return;
    vector<W> x(n),y(n);
    auto path=name(bucket);FILE* f=fopen(path.c_str(),"rb");assert(f);
    assert(fread(x.data(),8,n,f)==n && fgetc(f)==EOF && !ferror(f));assert(!fclose(f));
    size_t off[257]{},ptr[256];
    for(W k:x){assert(int(k>>50)==bucket);off[1+((k>>42)&255)]++;}
    for(int j=0;j<256;j++)off[j+1]+=off[j];
    copy_n(off,256,ptr);for(W k:x)y[ptr[(k>>42)&255]++]=k;
    vector<U> seconds;
    for(int j=0;j<256;j++){
        U start[4097]{},cur[4096];auto begin=y.begin()+off[j],end=y.begin()+off[j+1];
        for(auto it=begin;it!=end;it++)start[1+((*it>>30)&4095)]++;
        for(int t=0;t<4096;t++){
            W m=start[t+1];firstPairs+=m*(m?m-1:0)/2;start[t+1]+=start[t];
        }
        copy_n(start,4096,cur);seconds.resize(end-begin);
        for(auto it=begin;it!=end;it++){
            U a=*it>>30,b=*it&mask30,t=a&4095,i=cur[t]++;
            for(U k=start[t];k<i;k++)if(seconds[k]==b){
                printf("JOINT %u %u\n",a,b);jointPairs++;
            }
            seconds[i]=b;
        }
    }
    examined+=n;assert(!remove(path.c_str()));
}
int main(int argc,char** argv){
    assert(argc>=3 && (argc-3)%2==0);
    low=stoi(argv[1]);high=stoi(argv[2]);assert(0<=low && low<=high && high<=NB);
    for(int j=3;j<argc;j+=2){
        U a=stoul(argv[j]),b=stoul(argv[j+1]);assert(a<P && b<P);
        targets.push_back((W(a)<<30)|b);U v=a&mask20;filterA[v>>3]|=1u<<(v&7);
    }
    sort(targets.begin(),targets.end());setvbuf(stdout,nullptr,_IOLBF,0);init();
    void(*run[])()={nullptr,enumerate<1>,enumerate<2>,enumerate<3>,enumerate<4>,enumerate<5>,
        enumerate<6>,enumerate<7>,enumerate<8>,enumerate<9>,enumerate<10>,enumerate<11>,
        enumerate<12>,enumerate<13>,enumerate<14>};
    for(int m=1;m<=14;m++)run[m]();
    assert(visited==5469566585ull);printf("VISITED %llu\n",(unsigned long long)visited);
    for(int b=low;b<high;b++)flush(b);
    for(int b=low;b<high;b++){
        group(b);
        if((b+1-low)%16==0 || b+1==high)
            printf("GROUP %d %d %llu %llu %llu\n",low,b+1,(unsigned long long)examined,
                   (unsigned long long)firstPairs,(unsigned long long)jointPairs);
    }
    assert(examined==stored);
}
'''

def decode(tree):
    text = f"{tree:b}"
    assert len(text) == 58
    stack, nodes, size, ids = [], [], [], []
    for i, c in enumerate(text):
        if c == '1':
            stack.append([])
        else:
            ch = stack.pop()
            v = len(nodes)
            sig = [(size[u], ids[u]) for u in ch]
            assert sig == sorted(sig)
            code = 1
            for n, val in sig:
                code = (code << (2*n)) | val
            ids.append(code << 1)
            size.append(1+sum(n for n, _ in sig))
            nodes.append(ch)
            if stack:
                stack[-1].append(v)
            else:
                assert i == 57
    assert not stack and ids[-1] == tree and size[-1] == 29
    assert all(size[u] <= 14 for u in nodes[-1])
    return nodes

def interpolation_data(q):
    xs = [pow(q, k, p) for k in range(30)]
    assert len(set(xs)) == 30
    weights = []
    for x in xs:
        other = [y for y in xs if x != y]
        weights.append(prod(-y for y in other)*pow(prod(x-y for y in other) % p, -1, p) % p)
    return xs, weights

points = [interpolation_data(q) for q in (3, 9)]

def interpolate(nodes, xs, weights):
    # Finite proper-coloring sums at X=q^k interpolate the stable value at X=0.
    ans = 0
    for k in range(1, 30):
        dp = []
        for ch in nodes:
            row = xs[:k]
            for u in ch:
                s = sum(dp[u]) % p
                row = [a*(s-b) % p for a, b in zip(row, dp[u])]
            dp.append(row)
        ans += weights[k]*sum(dp[-1])
    return ans % p

def coeffs(nodes, W):
    bits = comb(W+29, 29).bit_length()
    mask, digit = (1 << ((W+1)*bits)) - 1, (1 << bits) - 1
    dp, sums = [], []
    for ch in nodes:
        row = [1 << (bits*c) for c in range(W+1)]
        for u in ch:
            row = [(a*(sums[u]-b)) & mask for a, b in zip(row, dp[u])]
        dp.append(row)
        sums.append(sum(row))
    return [(sums[-1] >> (bits*w)) & digit for w in range(W+1)]

def certify(key, records, expected):
    assert comb(len(records), 2) == expected
    assert len(set(i for i, _ in records)) == len({t for _, t in records}) == len(records)
    trees = {}
    for idx, tree in sorted(records):
        assert 0 <= idx < N
        nodes = decode(tree)
        assert tuple(interpolate(nodes, *pt) for pt in points) == key
        trees[tree] = nodes
    for a, b in combinations(trees, 2):
        for W in (12, 18, 30, 60, 120, 240, 406):
            x, y = coeffs(trees[a], W), coeffs(trees[b], W)
            w = next((w for w in range(W+1) if x[w] != y[w]), None)
            if w is not None:
                print("SPLIT", key, "IDs", a, b, "first weight", w, "counts", x[w], y[w], flush=True)
                break
        else:
            num = x[:]
            for j in range(1, 30):
                for i in range(406, j-1, -1):
                    num[i] -= num[i-j]
            enc = lambda t: f"{t:b}".translate(str.maketrans("10", "()"))
            print("COUNTEREXAMPLE", enc(a), enc(b), "common numerator ascending", num, flush=True)

with tempfile.TemporaryDirectory(prefix="ps29-final-", dir=".") as scratch:
    work = Path(scratch).resolve()
    exe = work / "sieve"
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=src, text=True, check=True)
    while lo < 953 or pending:
        remaining = 282 - (time.monotonic()-start)
        if remaining < 26:
            break
        if lo < 953:
            available = min(shutil.disk_usage(work).free//5, 16*2**30)
            width = (available - 256*2**20)//48_000_000
            assert width >= 1
            hi = min(953, lo+width)
        else:
            hi = lo
        args = [str(exe), str(lo), str(hi)] + [str(v) for key in pending for v in key]
        print("PASS", lo, hi, "recover", sorted(pending), flush=True)
        try:
            run = subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=remaining)
            output = run.stdout
            if run.returncode:
                print(output, run.stderr, flush=True)
                run.check_returncode()
            complete = True
        except subprocess.TimeoutExpired as e:
            output = e.stdout or b""
            if isinstance(output, bytes):
                output = output.decode()
            complete = False
        hits, new, last, visited = defaultdict(list), Counter(), None, False
        for line in output.splitlines():
            print(line, flush=True)
            tag, *nums = line.split()
            nums = list(map(int, nums))
            if tag == "HIT":
                a, b, idx, tree = nums
                hits[a, b].append((idx, tree))
            elif tag == "JOINT":
                new[tuple(nums)] += 1
            elif tag == "GROUP":
                last = nums
            elif tag == "VISITED":
                assert nums == [N]
                visited = True
        if visited:
            assert set(hits) == set(pending)
            for key, records in hits.items():
                certify(key, records, pending[key])
            resolved += sum(pending.values())
            pending.clear()
        if last:
            assert last[0] == lo
            endpoint = last[1]
            finished = Counter({k:v for k,v in new.items() if lo <= k[0] >> 20 < endpoint})
            assert sum(finished.values()) == last[4]
            totals = [x+y for x, y in zip(totals, last[2:])]
            pending.update(finished)
            lo = endpoint
        print("CHECKPOINT endpoint", lo, "trees/first-pairs/joint-pairs", totals,
              "adjudicated pairs", resolved, "pending", sorted(pending.items()),
              "seconds", round(time.monotonic()-start, 2), flush=True)
        assert resolved + sum(pending.values()) == totals[2]
        if not complete:
            break
        assert visited and lo == hi
    if lo == 953:
        assert totals[0] == N
    print("END", lo, totals, "adjudicated", resolved, "pending", sorted(pending.items()), "D29", D)
```
