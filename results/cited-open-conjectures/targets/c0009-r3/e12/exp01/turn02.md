```python
import itertools
import subprocess
import tempfile
from functools import lru_cache
from pathlib import Path

# Cut the lifted window at anchor c. The allowed lifts relative to c are 0..13.
# All copies of lift x must precede all copies of y if y-x >= 3.
# Lifts 0,1,2 may also occur as 11,12,13. Enumerate their entire clique
# first, then insert whole sites alternately on the two sides of the cut.
src = r"""
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
using Clock=chrono::steady_clock;
int c,w[10][32],t[11],seq[]={3,10,4,9,5,8,6,7};
bool red[14][14],expired,found;
long long trials[9],alive[9];
Clock::time_point deadline;

int longest(const int *s,int n){
    int row[32],best=1;
    fill(row,row+n,1);
    for(int j=1;j<n;j++){
        int col=1;
        for(int i=j-1;i>=0;i--) if(red[s[i]][s[j]]){
            int f=1+col,g=1+row[i];
            row[i]=max(row[i],f); col=max(col,g);
            best=max(best,max(f,g));
            if(best>=9) return best;
        }
    }
    return best;
}

void visit(int d,int n);
void insert_site(int d,int n,int z,int lo,int hi,int left,int *gaps,int u){
    if(left){
        for(int p=lo;p<=hi && !expired && !found;p++){
            gaps[u]=p;
            insert_site(d,n,z,p,hi,left-1,gaps,u+1);
        }
        return;
    }
    int *out=w[d+1],pos=0,v=0;
    for(int j=0;j<=n;j++){
        while(v<u && gaps[v]==j){out[pos++]=z; ++v;}
        if(j<n) out[pos++]=w[d][j];
    }
    visit(d+1,pos);
}
void visit(int d,int n){
    ++trials[d];
    if((trials[d]&32767)==0 && Clock::now()>=deadline){expired=true;return;}
    if(longest(w[d],n)>=9) return;
    ++alive[d];
    if(d==8){
        printf("CANDIDATE ");
        for(int j=0;j<n;j++) putchar("0123456789A"[(c+w[d][j])%11]);
        puts(""); fflush(stdout); found=true; return;
    }
    int z=seq[d],lo=0,hi=n;
    for(int j=0;j<n;j++){
        if(w[d][j]<=z-3) lo=j+1;
        if(w[d][j]>=z+3) hi=min(hi,j);
    }
    int gaps[4];
    insert_site(d,n,z,lo,hi,t[(c+z)%11],gaps,0);
}

int main(){
    for(int j=0;j<11;j++) t[j]=3-j%2;
    for(int x=0;x<14;x++) for(int y=0;y<14;y++){
        int v=abs(x-y)%11; red[x][y]=(min(v,11-v)<=2);
    }
    for(c=0;c<11;c++){
        // Site map i->10-i and reversing the word send anchor c to 8-c.
        int partner=(19-c)%11;
        if(c>partner) continue;
        memset(trials,0,sizeof trials); memset(alive,0,sizeof alive);
        expired=found=false; deadline=Clock::now()+chrono::seconds(38);
        int a[9],n=0;
        for(int z=0;z<3;z++) for(int j=0;j<t[(c+z)%11];j++) a[n++]=z;
        do{
            for(int cut=0;cut<=n && !expired && !found;cut++){
                for(int j=0;j<n;j++) w[0][j]=a[j]+(j<cut?0:11);
                visit(0,n);
            }
            if(expired || found) break;
        }while(next_permutation(a,a+n));
        printf("anchor=%d partner=%d %s trials/survivors by inserted sites:",
               c,partner,found?"FOUND":expired?"PARTIAL":"EXHAUSTED");
        for(int d=0;d<=8;d++) printf(" %lld/%lld",trials[d],alive[d]);
        puts(""); fflush(stdout);
        if(found) break;
    }
}
"""

def audit(word):
    w = tuple(int(x, 16) for x in word)
    n = len(w)
    assert tuple(w.count(i) for i in range(11)) == tuple(3-i%2 for i in range(11))
    def red(i, j):
        return (w[i]-w[j]) % 11 in {0,1,2,9,10}
    @lru_cache(None)
    def paths(i, j, length, low):
        if j-i+1 < length or not red(i,j):
            return 0
        if length == 2:
            return 1
        return sum(paths(k,j,length-1,False) if low else
                   paths(i,k,length-1,True) for k in range(i+1,j))
    pairs = list(itertools.combinations(range(n),2))
    r = [sum(paths(i,j,9,low) for i,j in pairs) for low in (True,False)]
    b = sum(not (red(i,j) or red(j,k) or red(k,l) or red(l,i))
            for i,j,k,l in itertools.combinations(range(n),4))
    print("certificate:", word, "blue edges",sum(not red(i,j) for i,j in pairs),
          "red low/high",r,"blue perimeters",b,flush=True)
    assert r == [0,0] and b == 0

with tempfile.TemporaryDirectory() as td:
    exe = str(Path(td)/"windows")
    subprocess.run(["c++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    with subprocess.Popen([exe],stdout=subprocess.PIPE,text=True) as p:
        for line in p.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("CANDIDATE "):
                audit(line.split()[1])
        assert p.wait() == 0
```
