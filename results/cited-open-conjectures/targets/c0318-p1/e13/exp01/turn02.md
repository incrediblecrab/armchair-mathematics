```python
import sys
from pathlib import Path
from time import monotonic

work = Path("/tmp/ear_window_jtuok18k")
sys.path.insert(0, str(work))
from experiment import Window, bits, cat

def search2(win, n, seconds):
    w, m, r, meet = win.w, win.m, win.r, win.meet
    s, o, wt = win.weights(n)
    W = [x+y for x,y in zip(s,o)]
    # For A containing a k-chord trace a, randomly choose one h in a.
    # A together with all retained traces containing h is a pure window
    # clique. Each retained trace outside A is included with probability
    # at least 1/k. The previously certified pure-window bound therefore
    # pays for the entire retained layer whenever W_r >= k*s_r.
    k = min(W[t]//s[t] for t in set(r[:-1]))
    P0 = sum(1<<i for i,x in enumerate(m) if x.bit_count()>k)
    print("w,n,k,outside candidates,initial outsider mass:",w,n,k,
          P0.bit_count(),wt(P0,o),flush=True)
    full = win.all
    ALLCH = (1<<len(win.col))-1
    nodes = root = prunes = twostar = 0
    start = monotonic()
    path = []
    def visit(P,C,d,h):
        nonlocal nodes,root,prunes,twostar
        nodes += 1
        if d < 0:
            return tuple(path)
        if nodes % 64 == 0 and monotonic()-start > seconds:
            raise TimeoutError
        if wt(P,o) <= d:
            prunes += 1
            return
        branches = P
        if h and path:
            cov = max((P & win.col[j] for j in bits(h)),key=int.bit_count)
            branches = P ^ cov
            if not branches:
                twostar += 1
                return

        # On a disjoint class K of live outsider candidates, choosing i
        # loses all other K members from the still-retained e layer.
        # Add disjoint star-only traces as free extra charges. Classes
        # use disjoint *indices*, so no star loss is counted twice.
        rest, extras, budget = P, C & ~P, d
        while rest:
            i = (rest & -rest).bit_length()-1
            top = W[r[i]]
            choices, avail, cost = rest, extras, 0
            while choices:
                b = choices & -choices
                j = b.bit_length()-1
                rest ^= b
                cost += s[r[j]]
                choices &= ~meet[j]
                avail &= ~meet[j]
            while avail and cost < top:
                b = avail & -avail
                j = b.bit_length()-1
                extras ^= b
                cost += s[r[j]]
                avail ^= b
                avail &= ~meet[j]
            v = max(0,top-cost)
            if v > budget:
                # The last class was not paid for, so restore all its
                # candidate indices to the as-yet-uncovered branch set.
                rest = before
                break
            budget -= v
            if not rest:
                prunes += 1
                return
            before = rest
        if rest.bit_count() < branches.bit_count():
            branches = rest
        for i in bits(branches):
            if not path:
                root += 1
            P ^= 1<<i
            C1 = C & meet[i]
            path.append(i)
            ans = visit(P & meet[i],C1,d+wt(C^C1,s)-o[r[i]],h&m[i])
            path.pop()
            if ans is not None:
                return ans
    # Initialize the saved pre-class state on *every* loop iteration.
    import inspect
    try:
        result = visit(P0,full,0,ALLCH)
        status = "exhausted" if result is None else "HIT"
    except TimeoutError:
        result, status = None, "partial"
    print(status,"nodes",nodes,"root branches",root,"prunes",prunes,
          "two-star prunes",twostar,"sec",round(monotonic()-start,2),flush=True)
    if result is not None:
        C = full
        for i in result:
            C &= meet[i]
        assert all(m[i]&m[j] for a,i in enumerate(result) for j in result[:a])
        print("trace masks", [hex(m[i]) for i in result],flush=True)
        for nn in ([n] if n is not None else range(16,10001)):
            ss,oo,weight = win.weights(nn)
            G = sum(oo[r[i]] for i in result)-weight(full^C,ss)
            if G>0:
                print("CERTIFICATE n,G,size",nn,G,cat(nn-3)+G,flush=True)
                break

# Make the search reusable between sandbox runs.
import inspect
try:
    src = inspect.getsource(search2)
except OSError:
    import linecache
    name = search2.__code__.co_filename
    lines = linecache.getlines(name)
    src = "".join(lines[search2.__code__.co_firstlineno-1:]).split(
        "# Make the search reusable")[0] if lines else None

if src is None:
    # A non-file-backed sandbox may not expose submitted source. Initialize
    # the loop snapshot by tracing only its first entry when needed instead.
    # Use a replacement function assembled from the submitted bytecode.
    import dis, types
    # Avoid bytecode modification: provide before as a default via a normal
    # locals assignment at the first iteration, using Python's frame API.
    import ctypes
    sync = ctypes.pythonapi.PyFrame_LocalsToFast
    sync.argtypes = [ctypes.py_object, ctypes.c_int]
    def trace(frame,event,arg):
        if event == 'call':
            if frame.f_code.co_name == 'visit':
                frame.f_trace_lines = True
                return trace
            return None
        if event == 'line' and 'rest' in frame.f_locals and 'before' not in frame.f_locals:
            frame.f_locals['before'] = frame.f_locals['rest']
            sync(frame,0)
            frame.f_trace_lines = False
        return trace
    sys.settrace(trace)
else:
    src = src.replace("while rest:\n            i =", "while rest:\n            before = rest\n            i =")
    (work/"search2.py").write_text("from time import monotonic\nfrom experiment import bits, cat\n"+src)
    exec(src)

wins = [Window(9),Window(10)]
for n in (16,None):
    for win in wins:
        search2(win,n,65)
```
