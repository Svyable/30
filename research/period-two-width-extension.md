# Period-two width: extend the seed-specific finite test

This supplements the original [period-two-width note](https://github.com/Svyable/30/blob/4dad85615f97890a74a11860360314de2f61d01d/research/period-two-width.md), independently of the open diagonal-cancellation stack #1–#4. The official [sideways uniqueness mechanism](https://github.com/WolframInstitute/Rule30PrizeKit/blob/7d3db02c24801be01b618a0d6514f565cda2dee4/lean/Ruliology/CellularAutomata/Rule30PeriodTwoSideways.lean) is the source of the conditional width obstruction.

## Finding

The earlier probe through T = 2048 observed first overshoot at most 9. That is not a uniform bound. For black onset T = 2171 the first nonzero forced left bit past depth T is at T+10; for T = 4019 it is at T+11. In particular any proposed uniform first-overshoot bound of 10 fails.

The new interval 2049 <= T <= 6144 has 2044 black center starts. Every one has a first forced black bit beyond the actual left support bound, within 24 extra positions. The maximum 11 was reproduced by a separate scalar position-array implementation. The two implementations use the same Rule 30 local rule, distinct representations and arithmetic paths. This is finite computation, not a proof of any infinite overshoot estimate or either prize. The previous note had not claimed a uniform bound.

Packed extension receipt (the first existing 1002 cases are not included here):

```json
{
  "tmax": 6144,
  "slack": 24,
  "count": 2044,
  "hist": {
    "1": 1035,
    "2": 511,
    "3": 243,
    "4": 133,
    "5": 54,
    "6": 34,
    "7": 15,
    "8": 12,
    "9": 3,
    "10": 3,
    "11": 1
  },
  "miss": [],
  "record": [
    [
      2049,
      5
    ],
    [
      2132,
      6
    ],
    [
      2163,
      7
    ],
    [
      2171,
      10
    ],
    [
      4019,
      11
    ]
  ]
}
```

Independent scalar witnesses, reporting the forced bits at depths T+1,...,T+12:

```json
[
  {
    "T": 2171,
    "H": 2183,
    "first": 10,
    "tail": "000000000111"
  },
  {
    "T": 4019,
    "H": 4031,
    "first": 11,
    "tail": "000000000010"
  }
]
```

## Reproduce

The existing pinned Python driver can recompute all starts with `python3 experiments/period_two_width.py --tmax 6144 --slack 24`; its full histogram includes the original interval. The newly run packed calculation is the same inversion using JS BigInt, with separate scalar witness reproduction. The scalar control below was executed directly in a V8 isolate. It does not rely on the packed code or the stored center sequence.

```js
function scalar(T,slack=12) {
  const H=T+slack,W=2*(T+H)+10,origin=T+H+3;
  let a=new Uint8Array(W),b=new Uint8Array(W);
  a[origin]=1;
  for(let t=1;t<=T;t++){
    for(let x=origin-t;x<=origin+t;x++)
      b[x]=a[x-1]^(a[x]|a[x+1]);
    [a,b]=[b,a];
  }
  if(!a[origin])throw Error('center not black');
  let rr=new Uint8Array(T+H+4),ss=new Uint8Array(T+H+4);
  for(let i=1;i<=T;i++)rr[i]=a[origin+i];
  let col=new Uint8Array(H+1),right=new Uint8Array(H+1);
  for(let t=0;t<=H;t++){
    col[t]=1-t%2;right[t]=rr[1];rr[0]=col[t];
    for(let p=1;p<=T+t+1;p++)ss[p]=rr[p-1]^(rr[p]|rr[p+1]);
    [rr,ss]=[ss,rr];
  }
  let first=null,tail=[];
  for(let d=1;d<=H;d++){
    let prev=new Uint8Array(H+1-d);
    for(let t=0;t<prev.length;t++)prev[t]=col[t+1]^(col[t]|right[t]);
    if(d>T){tail.push(prev[0]);if(first===null&&prev[0])first=d-T;}
    right=col;col=prev;
  }
  return {T,H,first,tail:tail.join('')};
}
console.log([2171,4019].map(T=>scalar(T)));
```

## Next falsifiable question

Instead of guessing a constant overshoot window from finite prefixes, seek a causal invariant forcing *some* nonzero bit past depth T for each actual black-start row. This would exclude an eventual alternating tail but not arbitrary periods. The active #4 cancellation proof route remains untouched. No Lean theorem or fresh kernel replay is claimed for this diagnostic; no priority or prize claim.
