#!/usr/bin/env python3
"""Independent finite controls; not a Lean proof or a Rule 30 prize claim."""
def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def formula(t):
    return t % 2 == 1 or ((t + 1).bit_length() - 1) % 2 == 0


def mixed_centers(initial, horizon):
    # Start with a cone large enough to compute every requested center exactly.
    row = {p: int(initial(p)) for p in range(-horizon, horizon + 1)}
    trace = []
    for t in range(horizon + 1):
        trace.append(bool(row[0]))
        row = {
            p: (row[p - 1] ^ (row[p] | row[p + 1]))
            if -1 <= p <= 1 else (row[p - 1] ^ row[p + 1])
            for p in range(-horizon + t + 1, horizon - t)
        }
    return trace


count = 0
endpoints = {4**h - 1: 2 * 4**h for h in range(11)}
endpoints.update({2 * 4**h - 1: 5 * 4**h for h in range(10)})
upper = {2 * 4**h for h in range(10)}
require(3 * count + 2 == endpoints[0], "empty prefix")
checks = endpoint_checks = sharp_checks = 0
for n in range(1, 2**20 + 1):
    count += formula(n - 1)
    require(2*n <= 3*count and 6*count <= 5*n+2, ("bound", n))
    checks += 1
    if n in endpoints:
        require(3*count + 2 == endpoints[n], ("endpoint", n))
        endpoint_checks += 1
    if n in upper:
        require(6*count == 5*n+2, ("sharp upper", n))
        sharp_checks += 1
trace_checks = 0
for pattern in range(16):
    def initial(p):
        return p == 0 or (3 <= p <= 9 and p % 2 == 1
                          and bool(pattern & (1 << ((p - 3) // 2))))
    trace = mixed_centers(initial, 256)
    require(trace == [formula(t) for t in range(257)], ("mixed trace", pattern))
    trace_checks += len(trace)
print(f"{checks} prefix bounds, {endpoint_checks} nonempty endpoints, "
      f"1 empty endpoint, {sharp_checks} sharp upper, {trace_checks} mixed cells")
